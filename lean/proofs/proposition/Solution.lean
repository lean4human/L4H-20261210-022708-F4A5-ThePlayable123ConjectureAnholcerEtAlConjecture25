import Target

open scoped BigOperators

universe u

private abbrev CounterexampleField := ULift.{u} (RatFunc (ZMod 3))

private noncomputable abbrev constantWeight : ZMod 3 →+* CounterexampleField.{u} :=
  algebraMap (ZMod 3) CounterexampleField.{u}

private abbrev CounterexampleGraph : SimpleGraph (Fin 4) := ⊤

-- The four vertex sums lie in the image of the same three-element field.
private theorem noSeparation
    (p : Playable123.Position CounterexampleGraph.edgeSet CounterexampleField.{u})
    (smallWeights : ∀ e, ∃ b, constantWeight b = (p.weight e).getD 0) :
    ¬ Playable123.separatesNeighbors CounterexampleGraph p.weight := by
  classical
  intro separates
  let : Fintype CounterexampleGraph.edgeSet := Fintype.ofFinite _
  choose weight mapsTo using smallWeights
  let sumAt (v : Fin 4) : ZMod 3 :=
    ∑ e : CounterexampleGraph.edgeSet, if v ∈ e.val then weight e else 0
  have mapSumAt (v : Fin 4) :
      constantWeight (sumAt v) = Playable123.incidentSum CounterexampleGraph p.weight v := by
    unfold sumAt Playable123.incidentSum
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro e _
    by_cases incident : v ∈ e.val <;> simp [incident, mapsTo]
  have injectiveSum : Function.Injective sumAt := by
    intro u v equal
    by_contra different
    apply separates u v ((SimpleGraph.top_adj u v).2 different)
    rw [← mapSumAt u, ← mapSumAt v, equal]
  have cardBound := Fintype.card_le_of_injective sumAt injectiveSum
  norm_num [Fintype.card_fin, ZMod.card] at cardBound

-- Mark every unassigned edge and offer the residue just below the common budget.
private theorem noWinning (rounds : ℕ)
    (p : Playable123.Position CounterexampleGraph.edgeSet CounterexampleField.{u})
    (budget : ℕ) (budgetBound : budget ≤ 3)
    (remainingBudget : ∀ e, p.weight e = none → p.offersLeft e = budget)
    (smallWeights : ∀ e, ∃ b, constantWeight b = (p.weight e).getD 0)
    (nextOffers : ∀ b : ZMod 3, b.val < budget → constantWeight b ∈ p.available) :
    ¬ Playable123.winningWithin CounterexampleGraph rounds p := by
  classical
  induction rounds generalizing p budget with
  | zero =>
    intro won
    exact noSeparation p smallWeights won.2.2
  | succ rounds ih =>
    intro won
    rcases won.2 with ⟨_, separates⟩ | ⟨incomplete, respond⟩
    · exact noSeparation p smallWeights separates
    let marked : Set CounterexampleGraph.edgeSet := {e | p.weight e = none}
    have nonemptyMarked : marked.Nonempty := by
      by_contra empty
      exact incomplete (fun e unassigned => empty ⟨e, unassigned⟩)
    have positiveBudget : 0 < budget := by
      obtain ⟨e, unassigned⟩ := nonemptyMarked
      rw [← remainingBudget e unassigned]
      exact won.1.2 e unassigned
    let offered : ZMod 3 := ((budget - 1 : ℕ) : ZMod 3)
    have offeredVal : offered.val = budget - 1 :=
      ZMod.val_natCast_of_lt (by omega)
    have available : constantWeight offered ∈ p.available :=
      nextOffers offered (by rw [offeredVal]; omega)
    obtain ⟨accepted, _, nextWin⟩ :=
      respond marked nonemptyMarked (fun _ h => h) (constantWeight offered) available
    apply ih (Playable123.reply p marked accepted (constantWeight offered)) (budget - 1)
      (by omega) ?_ ?_ ?_ nextWin
    · intro e unassigned
      have rejected : e ∉ accepted := by
        intro acceptedEdge
        simp [Playable123.reply, acceptedEdge] at unassigned
      have oldUnassigned : p.weight e = none := by
        simpa [Playable123.reply, rejected] using unassigned
      have wasMarked : e ∈ marked := oldUnassigned
      simp [Playable123.reply, wasMarked, rejected, remainingBudget e oldUnassigned]
    · intro e
      by_cases received : e ∈ accepted
      · exact ⟨offered, by simp [Playable123.reply, received]⟩
      · simpa [Playable123.reply, received] using smallWeights e
    · intro b valueBound
      change constantWeight b ∈ p.available \ {constantWeight offered}
      refine ⟨nextOffers b (by omega), ?_⟩
      intro same
      have sameValue : b = offered :=
        constantWeight.injective (Set.mem_singleton_iff.mp same)
      rw [sameValue, offeredVal] at valueBound
      exact Nat.lt_irrefl _ valueBound

theorem wishpool_disproof.{u_1} : ¬ wishpool_target_prop.{u_1} := by
  intro claimed
  let : Infinite CounterexampleField.{u_1} :=
    Infinite.of_injective (algebraMap (Polynomial (ZMod 3)) CounterexampleField.{u_1})
      (ULift.up_injective.comp (RatFunc.algebraMap_injective _))
  have noIsolated : Playable123.noIsolatedEdges CounterexampleGraph := by
    simp only [Playable123.noIsolatedEdges, CounterexampleGraph, SimpleGraph.top_adj]
    decide
  let initial : Playable123.Position CounterexampleGraph.edgeSet CounterexampleField.{u_1} :=
    { weight := fun _ => none, offersLeft := fun _ => 3, available := Set.univ }
  apply noWinning _ initial 3 le_rfl (fun _ _ => rfl) ?_ ?_
    (claimed 4 CounterexampleGraph noIsolated CounterexampleField.{u_1} Set.univ Set.infinite_univ)
  · intro e
    exact ⟨0, map_zero _⟩
  · intro b _
    exact Set.mem_univ _
