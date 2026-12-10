import Mathlib

open scoped BigOperators

universe u v

/-- An isolated edge is an edge whose two endpoints have no other neighbors. -/
def Playable123.noIsolatedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, G.Adj u v →
    (∃ x, G.Adj u x ∧ x ≠ v) ∨ (∃ x, G.Adj v x ∧ x ≠ u)

/-- None denotes an unweighted edge. Only unweighted edges use the offer counters. -/
structure Playable123.Position (E : Type v) (F : Type u) where
  weight : E → Option F
  offersLeft : E → ℕ
  available : Set F

def Playable123.safe {E : Type v} {F : Type u} (p : Playable123.Position E F) : Prop :=
  p.available.Nonempty ∧ ∀ e, p.weight e = none → 0 < p.offersLeft e

def Playable123.complete {E : Type v} {F : Type u} (p : Playable123.Position E F) : Prop :=
  ∀ e, p.weight e ≠ none

noncomputable def Playable123.incidentSum {n : ℕ} {F : Type u} [Field F]
    (G : SimpleGraph (Fin n)) (weight : G.edgeSet → Option F) (v : Fin n) : F := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  exact ∑ e : G.edgeSet, if v ∈ e.val then (weight e).getD 0 else 0

def Playable123.separatesNeighbors {n : ℕ} {F : Type u} [Field F]
    (G : SimpleGraph (Fin n)) (weight : G.edgeSet → Option F) : Prop :=
  ∀ u v, G.Adj u v →
    Playable123.incidentSum G weight u ≠ Playable123.incidentSum G weight v

/-- The reply accepts the offered value on the chosen subset and spends the other offers. -/
noncomputable def Playable123.reply {E : Type v} {F : Type u} (p : Playable123.Position E F)
    (marked accepted : Set E) (a : F) : Playable123.Position E F := by
  classical
  exact
    { weight := fun e => if e ∈ accepted then some a else p.weight e
      offersLeft := fun e => if e ∈ marked \ accepted then p.offersLeft e - 1 else p.offersLeft e
      available := p.available \ {a} }

/-- Lister chooses the marked edges and value before Painter chooses the accepted subset.
Each legal round from a safe position reduces the total budget over unweighted edges. -/
def Playable123.winningWithin {n : ℕ} {F : Type u} [Field F]
    (G : SimpleGraph (Fin n)) : ℕ → Playable123.Position G.edgeSet F → Prop
  | 0, p =>
      Playable123.safe p ∧ Playable123.complete p ∧ Playable123.separatesNeighbors G p.weight
  | rounds + 1, p =>
      Playable123.safe p ∧
        ((Playable123.complete p ∧ Playable123.separatesNeighbors G p.weight) ∨
          (¬ Playable123.complete p ∧
            ∀ marked : Set G.edgeSet, marked.Nonempty →
              marked ⊆ {e | p.weight e = none} →
              ∀ a ∈ p.available,
                ∃ accepted : Set G.edgeSet, accepted ⊆ marked ∧
                  Playable123.winningWithin G rounds (Playable123.reply p marked accepted a)))

/-- Conjecture 25, with the initial total offer budget as the round bound. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Playable123.noIsolatedEdges G →
    ∀ (F : Type u) [Field F] (A : Set F), A.Infinite →
      Playable123.winningWithin G (3 * Nat.card G.edgeSet)
        { weight := fun _ => none, offersLeft := fun _ => 3, available := A }
