import Target
import HirschAverage

theorem wishpool_solution : wishpool_target_prop := by
  intro d n dp dn hirsch
  have uniform (a : Forms605 d n) (b : Fin n → ℝ) (hs : simple605 a b) :
      avg605 a b ≤ (n:ℝ) := by
    let F := cells605 a b
    have h : ∀ s ∈ F, (diam605 (region605 a b s):ℝ) ≤ (n:ℝ) := by
      intro s hsF
      have le := Arrangement.diameter_of_active hs hirsch hsF
      have ca : (Arrangement.active a b s).card ≤ n := by
        simpa using Finset.card_le_univ (Arrangement.active a b s)
      exact_mod_cast (Nat.le_add_right _ _).trans (le.trans ca)
    unfold avg605
    by_cases hz : F.card = 0
    · change _/(F.card:ℝ) ≤ _
      rw [hz,Nat.cast_zero,div_zero]
      positivity
    · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz : 0 < (F.card:ℝ))).mpr
      calc
        _ ≤ ∑ _ ∈ F, (n:ℝ) := Finset.sum_le_sum h
        _ = _ := by simp [nsmul_eq_mul,F,mul_comm]
  obtain ⟨u,hu⟩ := Arrangement.maximum_of_uniform (by omega) uniform
  obtain ⟨a,b,hs,eq⟩ := hu.2
  refine ⟨u,hu,?_⟩
  rw [← eq]
  exact Arrangement.average_hirsch dp dn hs hirsch
