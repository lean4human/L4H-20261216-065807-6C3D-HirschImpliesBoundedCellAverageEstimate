import FacetSlice

namespace Arrangement

open Set Finset
open scoped Classical BigOperators

variable {d n : ℕ}

theorem diameter_of_active {a : Forms605 d n} {b : Fin n → ℝ}
    (hs : simple605 a b) (hirsch : hirsch605 d) {s : Fin n → Bool} (h : s ∈ cells605 a b) :
    diam605 (region605 a b s)+d ≤ (active a b s).card := by
  let I := active a b s
  let E : I ≃ Fin I.card := (Fintype.equivFin I).trans (finCongr (Fintype.card_coe I))
  let A : Forms605 d I.card := fun i => signed a s (E.symm i).1
  let B : Fin I.card → ℝ := fun i => bounds b s (E.symm i).1
  have nonzero (i : Fin I.card) : A i ≠ 0 := by
    have nz := hs.1 (E.symm i).1
    cases he : s (E.symm i).1 <;> simpa [A,signed,he] using nz
  obtain ⟨⟨p,hp⟩,bd⟩ := cells_mem.mp h
  have same : region605 A B (fun _ => true) = region605 a b s := by
    rw [region_eq a b s,bounded_by_active (show feasible a b s from ⟨p,hp⟩)]
    ext x
    constructor
    · intro hx i hi
      have t := hx (E ⟨i,hi⟩)
      change A (E ⟨i,hi⟩) x ≤ B (E ⟨i,hi⟩) at t
      simpa [A,B] using t
    · intro hx i
      change A i x ≤ B i
      exact hx (E.symm i).1 (E.symm i).2
  have full := hirsch I.card A B nonzero ⟨p,fun i => hp (E.symm i).1⟩
    (by rw [same,region_eq]; exact bd)
  rwa [same] at full

end Arrangement
