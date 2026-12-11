/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! On a block with three transverse radical directions, a
common vanishing hyperplane over the residue field determines the full
three-dimensional space of products by its defining linear form. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.QuadricRegularFactor

variable {k : Type} [Field k] [NeZero (2:k)]

private theorem linear_quotient_on_grid (Q : Poly k 3) (hom : Q.IsHomogeneous 2)
    (l : Dual k (Vec k 3)) (nl : l ≠ 0) (zero : ∀ t, l t=0 → eval t Q=0) :
    ∃ f : Dual k (Vec k 3), ∀ t, eval t Q=l t * f t := by
  obtain ⟨a,ha⟩ := DFunLike.ne_iff.mp nl
  change l a ≠ 0 at ha
  let e := (l a)⁻¹ • a
  have one : l e=1 := by simp [e,ha]
  obtain ⟨P⟩ := quadraticPolar_exists hom
  refine ⟨P.form e - (eval e Q) • l,fun t ↦ ?_⟩
  have ker : l (t-l t • e)=0 := by simp [one]
  have eq := P.diagonal (t-l t • e)
  rw [zero _ ker,mul_zero] at eq
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    P.symm.eq t e,P.diagonal] at eq
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  change 2*eval t Q=2*(l t * (P.form e t-eval e Q*l t))
  linear_combination eq

/-- The full output map is recovered from vanishing of the actual
radical quadrics on the ground hyperplane; its rows are radical vectors. -/
theorem coordinates_of_common_zero_of_three_radicals {N : ℕ} (M : Mat k N) (sym : M.IsSymm) (rank : M.rank+3=N)
    (B : Fin N → Poly k 3) (hom : ∀ i,(B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B)
    (l : Dual k (Vec k 3)) (nl : l≠0)
    (common : ∀ c : Vec k N, M *ᵥ c=0 → ∀ t, l t=0 → c ⬝ᵥ quadricZeroCentreOutputs B t=0) :
    ∃ L : Vec k N →ₗ[k] Vec k 3, (∀ x, L (M *ᵥ x)=0) ∧
      ∀ t, L (quadricZeroCentreOutputs B t)=l t • t := by
  classical
  let A := M.mulVecLin.ker
  let D : A →ₗ[k] (Vec k 3 → k) := LinearMap.pi fun t ↦
    (dotProductEquiv k _ (quadricZeroCentreOutputs B t)).comp A.subtype
  have value (c : A) (t) : D c t=c.val ⬝ᵥ quadricZeroCentreOutputs B t := by
    exact dotProduct_comm (quadricZeroCentreOutputs B t) c.val
  have inj : Function.Injective D := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (by
    intro c hc
    change c=0
    apply Subtype.ext
    apply essential c c.property
    intro t
    exact (value c t).symm.trans (congrFun (show D c=0 from hc) t)))
  let E : Dual k (Vec k 3) →ₗ[k] (Vec k 3 → k) := {
    toFun := fun f t ↦ l t * f t
    map_add' := fun f g ↦ funext fun t ↦ mul_add (l t) (f t) (g t)
    map_smul' := fun r f ↦ funext fun t ↦ mul_left_comm (l t) r (f t) }
  have incl : D.range ≤ E.range := by
    rintro _ ⟨c,rfl⟩
    let Q : Poly k 3 := ∑ i,MvPolynomial.C (c.val i)*B i
    have hQ : Q.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ (hom i).C_mul _
    have qv (t) : eval t Q = c.val ⬝ᵥ quadricZeroCentreOutputs B t := by
      simp only [Q,map_sum,map_mul,eval_C,dotProduct,quadricZeroCentreOutputs]
    obtain ⟨f,hf⟩ := linear_quotient_on_grid Q hQ l nl (fun t ht ↦ (qv t).trans (common c c.property t ht))
    exact ⟨f,funext fun t ↦ (hf t).symm.trans ((qv t).trans (value c t).symm)⟩
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dim
  have eq : D.range=E.range := Submodule.eq_of_le_of_finrank_le incl (by
    apply (LinearMap.finrank_range_le E).trans
    rw [Subspace.dual_finrank_eq,finrank_fin_fun,LinearMap.finrank_range_of_inj inj]
    change 3 ≤ finrank k M.mulVecLin.ker
    omega)
  have get (j : Fin 3) : ∃ c : A, D c=E (LinearMap.proj j) := by
    change E (LinearMap.proj j) ∈ D.range
    rw [eq]; exact LinearMap.mem_range_self E _
  choose c hc using get
  refine ⟨LinearMap.pi (fun j ↦ dotProductEquiv k (Fin N) (c j).val),fun x ↦ funext fun j ↦ ?_,
    fun t ↦ funext fun j ↦ ?_⟩
  · change (c j).val ⬝ᵥ M *ᵥ x=0
    rw [sym.dotProduct_mulVec_comm (x:=(c j).val) (y:=x),show M *ᵥ (c j).val =0 from (c j).property,dotProduct_zero]
  · exact (value (c j) t).symm.trans (congrFun (hc j) t)

theorem coordinates_of_common_zero (M : Mat k 7) (sym : M.IsSymm) (rank : M.rank=4)
    (B : Fin 7 → Poly k 3) (hom : ∀ i,(B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B)
    (l : Dual k (Vec k 3)) (nl : l≠0)
    (common : ∀ c : Vec k 7, M *ᵥ c=0 → ∀ t, l t=0 → c ⬝ᵥ quadricZeroCentreOutputs B t=0) :
    ∃ L : Vec k 7 →ₗ[k] Vec k 3, (∀ x, L (M *ᵥ x)=0) ∧
      ∀ t, L (quadricZeroCentreOutputs B t)=l t • t :=
  coordinates_of_common_zero_of_three_radicals M sym (by omega) B hom essential l nl common

end DimensionGrowth.QuadricRegularFactor
