import Mathlib

namespace Dispersion

abbrev Move (V : Type*) := V × V

def joint {V : Type*} (d : V → V → ℝ) (i j : Move V) : ℝ :=
  d i.2 j.2 - d i.1 j.1

def single {V : Type*} (d : V → V → ℝ) (i j : Move V) : ℝ :=
  d i.2 j.1 + d i.1 j.2 - 2*d i.1 j.1

theorem defect_bound {V : Type*} (d : V → V → ℝ) (i j : Move V) (ε : ℝ)
    (matched : d i.1 i.2 + d j.1 j.2 ≤ d i.1 j.2 + d i.2 j.1)
    (four : d i.1 j.1 + d i.2 j.2 ≤
      max (d i.1 i.2 + d j.1 j.2) (d i.1 j.2 + d i.2 j.1) + ε) :
    joint d i j ≤ single d i j + ε := by
  rw [max_eq_right matched] at four
  unfold joint single
  linarith

/-- E indexes unordered pairs of moves; L collects the unary terms. -/
theorem aggregate {V I : Type*} (d : V → V → ℝ) (E : Finset I) (i j : I → Move V) (L ε : ℝ)
    (matched : ∀ t ∈ E, d (i t).1 (i t).2 + d (j t).1 (j t).2 ≤
      d (i t).1 (j t).2 + d (i t).2 (j t).1)
    (four : ∀ t ∈ E, d (i t).1 (j t).1 + d (i t).2 (j t).2 ≤
      max (d (i t).1 (i t).2 + d (j t).1 (j t).2)
          (d (i t).1 (j t).2 + d (i t).2 (j t).1) + ε) :
    L + ∑ t ∈ E, joint d (i t) (j t) ≤
      (L + ∑ t ∈ E, single d (i t) (j t)) + E.card * ε := by
  have h := Finset.sum_le_sum (s := E) (fun t ht =>
    defect_bound d (i t) (j t) ε (matched t ht) (four t ht))
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
  linarith

theorem bipartite_gap (r t : ℝ) :
    t*(r-1) - t*(r-t) = t*(t-1) := by ring

/-- The averaged p-swap inequality is supplied in denominator-free form. -/
theorem radius_bound (r p G Q ε η : ℝ) (hr : 1 < r) (hp : 0 ≤ p)
    (hpr : p ≤ r) (total : 2*Q ≤ ε*r*(r-1))
    (avg : p*(r-1)*G+p*(p-1)*Q ≤ r*(r-1)*η) :
    2*p*(G+Q) ≤ 2*r*η + p*ε*r*(r-p) := by
  by_contra! bad
  have hpos := mul_pos (sub_pos.mpr bad) (sub_pos.mpr hr)
  have hnon := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hpr)) (sub_nonneg.mpr total)
  nlinarith only [hpos, hnon, avg]

end Dispersion

