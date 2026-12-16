import MaximumArrangement

namespace Arrangement

open Finset Set
open scoped Classical BigOperators

variable {d n : ℕ}

def touches (a : Forms605 d n) (b : Fin n → ℝ) (s : Fin n → Bool) (i : Fin n) : Prop :=
  ∃ x ∈ closedCell (signed a s) (bounds b s), a i x = b i

noncomputable def active (a : Forms605 d n) (b : Fin n → ℝ) (s : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (touches a b s)

theorem active_mem {a : Forms605 d n} {b : Fin n → ℝ} {s : Fin n → Bool} {i : Fin n} :
    i ∈ active a b s ↔ touches a b s i := by simp [active]

theorem signed_eq_iff {a : Forms605 d n} {b : Fin n → ℝ} {s : Fin n → Bool} {i : Fin n} {x : E605 d} :
    (signed a s) i x = bounds b s i ↔ a i x = b i := by
  cases hs : s i <;> simp [signed,bounds,hs]

theorem bounded_by_active {a : Forms605 d n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (feas : feasible a b s) :
    closedCell (signed a s) (bounds b s) =
      {x | ∀ i ∈ active a b s, (signed a s) i x ≤ bounds b s i} := by
  let A := signed a s
  let B := bounds b s
  obtain ⟨p,hp⟩ := feas
  have hp' (i : Fin n) : A i p < B i := hp i
  ext x
  constructor
  · exact fun h i _ => h i
  · intro h
    by_contra bad
    have ex : ∃ i, B i < A i x := by
      change ¬ ∀ i, A i x ≤ B i at bad
      push Not at bad
      exact bad
    let I := Finset.univ.filter (fun i => B i < A i x)
    let t (i : Fin n) := (B i-A i p)/(A i x-A i p)
    have ine : I.Nonempty := by
      obtain ⟨i,hi⟩ := ex
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨j,jm,small⟩ := Finset.exists_min_image I t ine
    have jc := (Finset.mem_filter.mp jm).2
    have jp : 0 < A j x-A j p := by linarith only [jc,hp' j]
    have tp : 0 < t j := div_pos (by linarith only [hp' j]) jp
    have t1 : t j ≤ 1 := (div_le_one jp).mpr (by linarith only [jc])
    let y := (1-t j) • p+t j • x
    have yy (i : Fin n) : A i y = A i p+t j*(A i x-A i p) := by
      dsimp [y]
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring
    have mem : y ∈ closedCell A B := by
      intro i
      have record : A i y ≤ B i := by
        rw [yy]
        by_cases he : B i < A i x
        · have di : 0 < A i x-A i p := by linarith only [he,hp' i]
          have dt := (le_div_iff₀ di).mp (small i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
          linarith only [dt]
        · have le := mul_le_mul_of_nonneg_left (le_of_not_gt he) tp.le
          have lp := mul_le_mul_of_nonneg_left (hp' i).le (sub_nonneg.mpr t1)
          linarith only [le,lp]
      exact record
    have yj : A j y = B j := by
      rw [yy,div_mul_cancel₀ _ jp.ne']
      ring
    have active_j : j ∈ active a b s := active_mem.mpr ⟨y,mem,signed_eq_iff.mp yj⟩
    exact jc.not_ge (h j active_j)

end Arrangement
