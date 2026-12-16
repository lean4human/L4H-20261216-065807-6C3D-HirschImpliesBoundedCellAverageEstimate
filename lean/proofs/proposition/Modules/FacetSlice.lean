import ActiveFacets

namespace Arrangement

open Set Finset
open scoped Classical

variable {d n : ℕ}

theorem equalities_card_le {a : Forms605 d n} {b : Fin n → ℝ}
    (hs : simple605 a b) (x : E605 d) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => a i x = b i)).card ≤ d := by
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => a i x = b i)
  change S.card ≤ d
  by_contra! big
  have h : d+1 ≤ S.card := by omega
  obtain ⟨T,ht,size⟩ := Finset.exists_subset_card_eq h
  exact hs.2.2 T size ⟨x,fun i hi => (Finset.mem_filter.mp (ht hi)).2⟩

theorem strict_away_from {a : Forms605 d n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hs : simple605 a b) (dn : d ≤ n) {i : Fin n}
    (touch : touches a b s i) :
    ∃ x : E605 d, a i x = b i ∧
      ∀ j, j ≠ i → (signed a s) j x < bounds b s j := by
  obtain ⟨p,hp,hpi⟩ := touch
  let S := ((Finset.univ : Finset (Fin n)).filter (fun j => a j p = b j))
  obtain ⟨T,hT,_,size⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
    (equalities_card_le hs p) (by simpa using dn)
  let r (j : T) : ℝ := if j.1 = i then 0 else if s j.1 then -1 else 1
  obtain ⟨v,hv⟩ := eval_surjective hs size r
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpi⟩
  have vi : a i v = 0 := by
    have h := congrFun hv ⟨i,hT hi⟩
    simpa [r] using h
  let A := signed a s
  let B := bounds b s
  have neg (j : Fin n) (hj : j ∈ S) (ne : j ≠ i) : A j v = -1 := by
    have h := congrFun hv ⟨j,hT hj⟩
    have h' : a j v = (if s j then (-1:ℝ) else 1) := by simpa [r,ne] using h
    cases sign : s j <;> simp [A,signed,sign,h'] at *
  let pth (t : ℝ) : E605 d := p+t • v
  let J := Finset.univ.filter (fun j : Fin n => j ∉ S)
  let O : Set ℝ := ⋂ j ∈ J, {t | A j (pth t) < B j}
  have cp : Continuous pth := continuous_const.add (continuous_id.smul continuous_const)
  have isopen : IsOpen O := isOpen_biInter_finset (fun j _ =>
    isOpen_lt ((LinearMap.continuous_of_finiteDimensional (A j)).comp cp) continuous_const)
  have h0 : (0:ℝ) ∈ O := by
    simp only [O,Set.mem_iInter,Set.mem_ofPred_eq]
    intro j hj
    have ne : ¬ a j p = b j := fun he => (Finset.mem_filter.mp hj).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have strict : A j p < B j := (hp j).lt_of_ne (fun h => ne (signed_eq_iff.mp h))
    simpa [pth] using strict
  obtain ⟨ε,ep,sub⟩ := Metric.isOpen_iff.mp isopen 0 h0
  have ep2 : 0 < ε/2 := by positivity
  have et : ε/2 ∈ O := sub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ep2]; linarith)
  refine ⟨pth (ε/2),?_,?_⟩
  · unfold pth
    rw [map_add,map_smul,smul_eq_mul,vi,mul_zero,add_zero,hpi]
  · intro j ne
    by_cases h : j ∈ S
    · change A j (pth (ε/2)) < B j
      have act : a j p = b j := (Finset.mem_filter.mp h).2
      have p : A j p = B j := signed_eq_iff.mpr act
      unfold pth
      rw [map_add,map_smul,smul_eq_mul,p,neg j h ne]
      linarith
    · have jJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact Set.mem_iInter.mp (Set.mem_iInter.mp et j) jJ

theorem when_head_touches {a : Forms605 d n} {b : Fin n → ℝ}
    {g : E605 d →ₗ[ℝ] ℝ} {c : ℝ} (hs : simple605 (withHead g a) (headBounds c b))
    (dn : d ≤ n+1) {s : Fin (n+1) → Bool}
    (h : s ∈ cells605 (withHead g a) (headBounds c b))
    (t : (0 : Fin (n+1)) ∈ active (withHead g a) (headBounds c b) s) :
    Fin.tail s ∈ sliceCells a b g c := by
  apply slice_mem.mpr
  refine ⟨?_,?_⟩
  · obtain ⟨x,eq,hx⟩ := strict_away_from hs dn (active_mem.mp t)
    refine ⟨x,fun j => ?_,eq⟩
    exact hx j.succ (Fin.succ_ne_zero _)
  · apply bounded_mono (Q := closedCell (signed (withHead g a) s) (bounds (headBounds c b) s)) ?_
      (cells_mem.mp h).2
    rintro x ⟨xC,eq⟩ j
    induction j using Fin.cases with
    | zero =>
      cases h : s 0 <;> simp [signed,bounds,withHead,headBounds,h,eq]
    | succ j => exact xC j

end Arrangement
