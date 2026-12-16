import FacetSum

namespace Arrangement

open Set Finset
open scoped Classical BigOperators

theorem average_hirsch {d n : ℕ} (dp : 1 ≤ d) (dn : d+1 ≤ n)
    {a : Forms605 d n} {b : Fin n → ℝ} (hs : simple605 a b) (hirsch : hirsch605 d) :
    avg605 a b ≤ (d:ℝ)+2*d/((n:ℝ)-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let F := cells605 a b
  let c := (m:ℕ).choose (r+1)
  let s := ∑ z ∈ F, diam605 (region605 a b z)
  have card : F.card = c := by
    unfold F c
    simpa using table_count (m+1) (r+1) dp (by omega) a b hs
  have cp : 0 < (c:ℝ) := by exact_mod_cast Nat.choose_pos (show r+1 ≤ m by omega)
  have add : s+(r+1)*c ≤ (m+1)*(2*(m-1).choose r) := by
    calc
      _ = ∑ z ∈ F, (diam605 (region605 a b z)+(r+1)) := by
        rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,card,mul_comm c]
      _ ≤ ∑ z ∈ F, (active a b z).card := Finset.sum_le_sum (fun z hz => diameter_of_active hs hirsch hz)
      _ ≤ _ := facet_incidence_sum hs (by omega)
  have hchoose : (m-1).choose r * m = c*(r+1) := by
    have h := Nat.add_one_mul_choose_eq (m-1) r
    rw [show m-1+1=m by omega,mul_comm m] at h
    exact h
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have choose_real : ((m-1).choose r:ℝ) * (m:ℝ) = (c:ℝ)*(r+1) := by exact_mod_cast hchoose
  have add_real : (s:ℝ)+((r:ℝ)+1)*(c:ℝ) ≤ ((m:ℝ)+1)*(2*((m-1).choose r:ℝ)) := by
    exact_mod_cast add
  unfold avg605
  rw [← Nat.cast_sum]
  change (s:ℝ)/(F.card:ℝ) ≤ _
  rw [card]
  push_cast
  rw [add_sub_cancel_right]
  apply (div_le_iff₀ cp).mpr
  have e : (((r:ℝ)+1)+2*((r:ℝ)+1)/(m:ℝ))*(c:ℝ) =
      ((m:ℝ)+1)*(2*((m-1).choose r:ℝ))-((r:ℝ)+1)*(c:ℝ) := by
    apply (mul_left_inj' mp.ne').mp
    field_simp [mp.ne']
    linear_combination -2*((m:ℝ)+1)*choose_real
  linarith only [add_real,e]

end Arrangement
