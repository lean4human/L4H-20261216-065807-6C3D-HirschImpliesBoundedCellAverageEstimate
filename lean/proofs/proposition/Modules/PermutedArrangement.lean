import DiameterByFacets

namespace Arrangement

open Finset Set
open scoped Classical BigOperators

variable {d n : ℕ}

def permForms (a : Forms605 d n) (e : Fin n ≃ Fin n) : Forms605 d n := a ∘ e

def permBounds (b : Fin n → ℝ) (e : Fin n ≃ Fin n) : Fin n → ℝ := b ∘ e

theorem perm_simple {a : Forms605 d n} {b : Fin n → ℝ}
    (hs : simple605 a b) (e : Fin n ≃ Fin n) :
    simple605 (permForms a e) (permBounds b e) := by
  have eval (T : Finset (Fin n)) (x : E605 d) :
      (∀ j ∈ T, permForms a e j x = permBounds b e j) ↔
        (∀ j ∈ T.map e.toEmbedding, a j x = b j) := by
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact h j hj
    · intro h i hi
      exact h (e i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  refine ⟨fun i => hs.1 (e i),fun T h => ?_,fun T h => ?_⟩
  · obtain ⟨x,hx,huniq⟩ := hs.2.1 (T.map e.toEmbedding) (by simpa using h)
    exact ⟨x,(eval T x).mpr hx,fun y hy => huniq y ((eval T y).mp hy)⟩
  · exact fun ⟨x,hx⟩ => hs.2.2 _ (by simpa using h) ⟨x,(eval T x).mp hx⟩

theorem perm_closed (a : Forms605 d n) (b : Fin n → ℝ)
    (e : Fin n ≃ Fin n) (s : Fin n → Bool) :
    closedCell (signed (permForms a e) (s ∘ e)) (bounds (permBounds b e) (s ∘ e)) =
      closedCell (signed a s) (bounds b s) := by
  ext x
  change (∀ i, (signed a s) (e i) x ≤ bounds b s (e i)) ↔ _
  exact ⟨fun h i => by simpa using h (e.symm i),fun h i => h (e i)⟩

theorem perm_strict (a : Forms605 d n) (b : Fin n → ℝ)
    (e : Fin n ≃ Fin n) (s : Fin n → Bool) :
    strictCell (signed (permForms a e) (s ∘ e)) (bounds (permBounds b e) (s ∘ e)) =
      strictCell (signed a s) (bounds b s) := by
  ext x
  change (∀ i, (signed a s) (e i) x < bounds b s (e i)) ↔ _
  exact ⟨fun h i => by simpa using h (e.symm i),fun h i => h (e i)⟩

theorem perm_cell {a : Forms605 d n} {b : Fin n → ℝ} (e : Fin n ≃ Fin n)
    {s : Fin n → Bool} (h : s ∈ cells605 a b) :
    s ∘ e ∈ cells605 (permForms a e) (permBounds b e) := by
  rw [cells_mem,feasible,perm_strict a b e s,perm_closed a b e s]
  exact cells_mem.mp h

theorem perm_active {a : Forms605 d n} {b : Fin n → ℝ} (e : Fin n ≃ Fin n)
    {s : Fin n → Bool} {i : Fin n} (h : e i ∈ active a b s) :
    i ∈ active (permForms a e) (permBounds b e) (s ∘ e) := by
  rw [active_mem,touches,perm_closed a b e s]
  exact active_mem.mp h

end Arrangement
