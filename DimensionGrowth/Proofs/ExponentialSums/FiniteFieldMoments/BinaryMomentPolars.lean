/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Analytic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! The binary matching equations in the fourth moment of the nine-variable fourth-moment argument.
Two independent binary quadrics impose two independent linear conditions
on the three coefficients of the product of two binary linear forms.
Unique factorization into projective directions bounds the number of pairs. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {m : ℕ}

def binaryMomentIndices : Fin 3 → (Fin 2 →₀ ℕ) :=
  ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2]

/-- Rows in the order X₀², X₀X₁, X₁². -/
def binaryMomentRows (b : Fin m → Poly k 2) : Matrix (Fin m) (Fin 3) k :=
  Matrix.of fun i j ↦ (b i).coeff (binaryMomentIndices j)

private def binaryExpansion (k : Type) [Field k] : Vec k 3 →ₗ[k] Poly k 2 :=
  Fintype.linearCombination k (fun j ↦ monomial (binaryMomentIndices j) (1:k))

private theorem binaryExpansion_row (b : Fin m → Poly k 2) (hb : ∀ i, (b i).IsHomogeneous 2)
    (i : Fin m) : binaryExpansion k ((binaryMomentRows b).row i) = b i := by
  classical
  ext d
  rw [binaryExpansion,Fintype.linearCombination_apply]
  change (∑ j, (b i).coeff (binaryMomentIndices j) • monomial (binaryMomentIndices j) (1:k)).coeff d = _
  have inds : Function.Injective binaryMomentIndices := by
    intro i j h
    have coord := DFunLike.congr_fun h 0
    clear h
    fin_cases i <;> fin_cases j <;> simp [binaryMomentIndices] at coord ⊢
  by_cases hd : ∃ j, binaryMomentIndices j = d
  · obtain ⟨j,rfl⟩ := hd
    simp [coeff_monomial,inds.eq_iff]
  · have zero : (b i).coeff d = 0 := by
      by_contra nz
      have deg : d 0 + d 1 = 2 := by
        simpa [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_two] using hb i nz
      apply hd
      rcases (show d 0 = 2 ∨ d 0 = 1 ∨ d 0 = 0 by omega) with h | h | h
      · refine ⟨0, Finsupp.ext fun j ↦ ?_⟩
        fin_cases j <;> simp [binaryMomentIndices] <;> omega
      · refine ⟨1, Finsupp.ext fun j ↦ ?_⟩
        fin_cases j <;> simp [binaryMomentIndices] <;> omega
      · refine ⟨2, Finsupp.ext fun j ↦ ?_⟩
        fin_cases j <;> simp [binaryMomentIndices] <;> omega
    have ne (j : Fin 3) : binaryMomentIndices j ≠ d := fun hj ↦ hd ⟨j,hj⟩
    simp [zero,coeff_monomial,ne]

theorem binaryMomentRows_rank (b : Fin m → Poly k 2) (hb : ∀ i, (b i).IsHomogeneous 2)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range b))) : 2 ≤ (binaryMomentRows b).rank := by
  let U := Submodule.span k (Set.range (binaryMomentRows b).row)
  have eq : U.map (binaryExpansion k) = Submodule.span k (Set.range b) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (fun f : Fin m → Poly k 2 ↦ Submodule.span k (Set.range f))
      (funext (binaryExpansion_row b hb))
  rw [← eq] at rank
  exact (rank.trans (Submodule.finrank_map_le ..)).trans_eq (binaryMomentRows b).finrank_span_range_row

def binaryMomentValue (x : Vec k 2) : Vec k 3 := ![x 0 ^ 2, x 0 * x 1, x 1 ^ 2]

/-- Polarization of the three coefficient coordinates. -/
def binaryMomentPolar (x y : Vec k 2) : Vec k 3 :=
  ![2*x 0*y 0, x 0*y 1+x 1*y 0, 2*x 1*y 1]

theorem binaryMomentRows_eval (b : Fin m → Poly k 2) (hb : ∀ i, (b i).IsHomogeneous 2)
    (x : Vec k 2) (i : Fin m) :
    eval x (b i) = (binaryMomentRows b).mulVec (binaryMomentValue x) i := by
  conv_lhs => rw [← binaryExpansion_row b hb i]
  simp [binaryExpansion,Fintype.linearCombination_apply,Fin.sum_univ_three,smul_eq_C_mul,
    eval_monomial,binaryMomentIndices,binaryMomentValue,Matrix.mulVec,dotProduct,Finsupp.prod_add_index,
    Finsupp.prod_single_index, pow_add]

private theorem polar_ne_zero {x y : Vec k 2} (two : (2:k) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) : binaryMomentPolar x y ≠ 0 := by
  intro h
  have h₀ : 2*x 0*y 0 = 0 := congrFun h 0
  have h₁ : x 0*y 1+x 1*y 0 = 0 := congrFun h 1
  have h₂ : 2*x 1*y 1 = 0 := congrFun h 2
  have xy (z : Vec k 2) (hz : z ≠ 0) : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! e
    exact hz (funext fun i ↦ by fin_cases i <;> simp [e])
  rcases xy x hx with x0 | x1
  · have y0 := (mul_eq_zero.mp h₀).resolve_left (mul_ne_zero two x0)
    have y1 := (mul_eq_zero.mp (by simpa [y0] using h₁ : x 0*y 1 = 0)).resolve_left x0
    exact (xy y hy).elim (· y0) (· y1)
  · have y1 := (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero two x1)
    have y0 := (mul_eq_zero.mp (by simpa [y1] using h₁ : x 1*y 0 = 0)).resolve_left x1
    exact (xy y hy).elim (· y0) (· y1)

private def binaryWedge (u v : Vec k 2) : k := u 0*v 1-u 1*v 0

private theorem wedge_zero_on_line {u x : Vec k 2} (nz : u ≠ 0)
    (h : binaryWedge u x = 0) : x ∈ k ∙ u := by
  change u 0*x 1-u 1*x 0 = 0 at h
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := fun z ↦ nz (funext fun i ↦ by fin_cases i <;> simp [h₀,z])
    have x₀ : x 0 = 0 := (mul_eq_zero.mp (by simpa [h₀] using h : u 1*x 0 = 0)).resolve_left h₁
    refine Submodule.mem_span_singleton.mpr ⟨x 1 / u 1,funext fun i ↦ ?_⟩
    fin_cases i <;> simp [h₀,x₀,h₁]
  · refine Submodule.mem_span_singleton.mpr ⟨x 0 / u 0,funext fun i ↦ ?_⟩
    fin_cases i <;> simp [h₀]
    field_simp
    linear_combination -h

private theorem polar_directions {a b x y : Vec k 2} {c : k} (two : (2:k) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : c • binaryMomentPolar a b = binaryMomentPolar x y) :
    (x ∈ k ∙ a ∨ x ∈ k ∙ b) ∧ (y ∈ k ∙ a ∨ y ∈ k ∙ b) := by
  have comp (z : Vec k 2) : 2*c*(binaryWedge a z * binaryWedge b z) =
      2*(binaryWedge x z * binaryWedge y z) := by
    have h₀ : c * (2*a 0*b 0) = 2*x 0*y 0 := congrFun h 0
    have h₁ : c * (a 0*b 1 + a 1*b 0) = x 0*y 1 + x 1*y 0 := congrFun h 1
    have h₂ : c * (2*a 1*b 1) = 2*x 1*y 1 := congrFun h 2
    unfold binaryWedge
    linear_combination z 1^2*h₀ - 2*z 0*z 1*h₁ + z 0^2*h₂
  have lines (z : Vec k 2) (hz : z=x ∨ z=y) : z ∈ k ∙ a ∨ z ∈ k ∙ b := by
    have van : binaryWedge x z * binaryWedge y z = 0 := by
      rcases hz with rfl | rfl <;> simp [binaryWedge,mul_comm]
    have both := mul_eq_zero.mp ((mul_eq_zero.mp (by simpa [van] using comp z :
      (2*c)*(binaryWedge a z * binaryWedge b z) = 0)).resolve_left (mul_ne_zero two hc))
    exact both.imp (wedge_zero_on_line ha) (wedge_zero_on_line hb)
  exact ⟨lines x (Or.inl rfl),lines y (Or.inr rfl)⟩

/-- Over every odd finite field, a rank-two system of binary quadrics
has at most 6 q² pairs on which all its polar forms vanish. -/
theorem binaryMomentPolar_count [Fintype k] (M : Matrix (Fin m) (Fin 3) k)
    (two : (2:k) ≠ 0) (rank : 2 ≤ M.rank) :
    {p : Vec k 2 × Vec k 2 | M.mulVec (binaryMomentPolar p.1 p.2) = 0}.ncard ≤
      6 * Fintype.card k ^ 2 := by
  classical
  let S := {p : Vec k 2 × Vec k 2 | M.mulVec (binaryMomentPolar p.1 p.2) = 0}
  let Z := ({0} : Set (Vec k 2)) ×ˢ Set.univ ∪ Set.univ ×ˢ ({0} : Set (Vec k 2))
  have axes : Z.ncard ≤ 2 * Fintype.card k ^ 2 := by
    simpa [Z,Set.ncard_prod,Nat.card_eq_fintype_card,two_mul] using Set.ncard_union_le
      (({0} : Set (Vec k 2)) ×ˢ (Set.univ : Set (Vec k 2))) ((Set.univ : Set (Vec k 2)) ×ˢ ({0} : Set (Vec k 2)))
  by_cases found : ∃ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0
  · obtain ⟨⟨a,b⟩,root,ha,hb⟩ := found
    let D : Set (Vec k 2) := (k ∙ a : Submodule k _) ∪ (k ∙ b : Submodule k _)
    have line (u : Vec k 2) : ((k ∙ u : Submodule k (Vec k 2)) : Set (Vec k 2)).ncard ≤ Fintype.card k := by
      have eq : ((k ∙ u : Submodule k (Vec k 2)) : Set (Vec k 2)) = (fun t : k ↦ t • u) '' Set.univ := by
        ext v; simp [Submodule.mem_span_singleton]
      rw [eq]
      simpa [Nat.card_eq_fintype_card] using (Set.ncard_image_le (f := fun t : k ↦ t • u) (s := Set.univ))
    have nd : D.ncard ≤ 2 * Fintype.card k :=
      (Set.ncard_union_le _ _).trans ((Nat.add_le_add (line a) (line b)).trans_eq (two_mul _).symm)
    have cap : finrank k (LinearMap.ker M.mulVecLin) ≤ 1 := by
      have dims := M.mulVecLin.finrank_range_add_finrank_ker
      rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi, Fintype.card_fin] at dims
      omega
    obtain ⟨w,gen⟩ := finrank_le_one_iff.mp cap
    obtain ⟨s,hs⟩ := gen ⟨binaryMomentPolar a b,root⟩
    have hs' : s • w.val = binaryMomentPolar a b := congrArg Subtype.val hs
    have ns : s ≠ 0 := fun z ↦ polar_ne_zero two ha hb (by simpa [z] using hs'.symm)
    have sub : S ⊆ Z ∪ D ×ˢ D := by
      rintro ⟨x,y⟩ h
      by_cases nx : x = 0
      · exact Or.inl (Or.inl ⟨nx,Set.mem_univ _⟩)
      by_cases ny : y = 0
      · exact Or.inl (Or.inr ⟨Set.mem_univ _,ny⟩)
      obtain ⟨t,ht⟩ := gen ⟨binaryMomentPolar x y,h⟩
      have ht' : t • w.val = binaryMomentPolar x y := congrArg Subtype.val ht
      have nt : t ≠ 0 := fun z ↦ polar_ne_zero two nx ny (by simpa [z] using ht'.symm)
      apply Or.inr
      apply polar_directions two ha hb (div_ne_zero nt ns)
      rw [← hs',smul_smul,div_mul_cancel₀ _ ns,ht']
    calc
      S.ncard ≤ (Z ∪ D ×ˢ D).ncard := Set.ncard_le_ncard sub
      _ ≤ Z.ncard + (D ×ˢ D).ncard := Set.ncard_union_le _ _
      _ ≤ 2*Fintype.card k^2 + (2*Fintype.card k)*(2*Fintype.card k) := by rw [Set.ncard_prod]; gcongr
      _ = _ := by ring
  · have sub : S ⊆ Z := by
      rintro p hp
      by_cases x : p.1 = 0
      · exact Or.inl ⟨x,Set.mem_univ _⟩
      exact Or.inr ⟨Set.mem_univ _,by by_contra y; exact found ⟨p,hp,x,y⟩⟩
    exact (Set.ncard_le_ncard sub).trans (axes.trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 6)))

end DimensionGrowth
