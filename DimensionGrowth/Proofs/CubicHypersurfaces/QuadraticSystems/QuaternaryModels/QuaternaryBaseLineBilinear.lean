/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilSmoothImage
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Quadrics through a base line are linear in the two coordinates
along it. The mixed terms are a fixed linear image of the Segre tensor.
On a nonlinear image surface, a fibre with two independent mixed
columns cannot acquire a third independent vector from its constant term. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

@[expose] def segreRightMap (x : Vec k 2) : Vec k 2 →ₗ[k] Vec k 4 where
  toFun := binarySegre x
  map_add' a b := by funext i; fin_cases i <;> simp [binarySegre,mul_add]
  map_smul' c a := by funext i; fin_cases i <;> simp [binarySegre] <;> ring

structure QuaternaryBaseFrame {f : ℕ} (M : NormalForms k 4 f) where
  source : (Vec k 2 × Vec k 2) ≃ₗ[k] Vec k 4
  mixed : Vec k 4 →ₗ[k] Vec k f
  split : ∀ x y,M.mapValue (source (x,y))=M.mapValue (source (x,0))+mixed (binarySegre x y)

/-- Construct the mixed tensor using the normal and tangential binary
coordinates in one complement of the given base line. -/
theorem quaternaryBaseFrame_marked {f : ℕ} [NeZero (2:k)] (M : NormalForms k 4 f)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (base : ∀ y∈U,M.mapValue y=0) :
    ∃ D : QuaternaryBaseFrame M,∀ x y,D.source (x,y)∈U ↔ x=0 := by
  obtain ⟨W,comp⟩ := U.exists_isCompl
  let S := W.prodEquivOfIsCompl U comp.symm
  have dim := S.finrank_eq
  rw [finrank_prod,finrank_fin_fun,two] at dim
  have twoW : finrank k W=2 := by omega
  let E := (((finBasisOfFinrankEq k W twoW).equivFun.symm).prodCongr
    ((finBasisOfFinrankEq k U two).equivFun.symm)).trans S
  let I := E.toLinearMap.comp (LinearMap.inl k (Vec k 2) (Vec k 2))
  let J := E.toLinearMap.comp (LinearMap.inr k (Vec k 2) (Vec k 2))
  have jy (y) : J y∈U := by
    change (((finBasisOfFinrankEq k W twoW).equivFun.symm 0 : W) : Vec k 4)+
      ((finBasisOfFinrankEq k U two).equivFun.symm y : U)∈U
    rw [map_zero,Submodule.coe_zero,zero_add]; exact Subtype.property _
  have sum (x y : Vec k 2) : E (x,y)=I x+J y := by
    change E (x,y)=E (x,0)+E (0,y)
    rw [←map_add]; congr 1; ext <;> simp
  let e (i : Fin 2) : Vec k 2 := Pi.single i 1
  have split {V : Type} [AddCommGroup V] [Module k V] (L : Vec k 2 →ₗ[k] V) (x : Vec k 2) :
      L x=x 0 • L (e 0)+x 1 • L (e 1) := by
    rw [←map_smul,←map_smul,←map_add]
    apply congrArg L
    funext i; fin_cases i <;> simp [e]
  let H i := quadricHessian k 4 (M.outputs i)
  let w (r s : Fin 2) (i : Fin f) := (H i*ᵥJ (e s)) ⬝ᵥ I (e r)
  let T := Fintype.linearCombination k ![w 0 0,w 0 1,w 1 0,w 1 1]
  have marked (x y : Vec k 2) : E (x,y)∈U ↔ x=0 := by
    have wi : I x∈W := by
      change (((finBasisOfFinrankEq k W twoW).equivFun.symm x : W) : Vec k 4)+
        (((finBasisOfFinrankEq k U two).equivFun.symm 0 : U) : Vec k 4)∈W
      rw [map_zero,Submodule.coe_zero,add_zero];exact Subtype.property _
    rw [sum]
    constructor
    · intro inside
      have both : I x∈W⊓U := ⟨wi,by simpa using U.sub_mem inside (jy y)⟩
      rw [comp.symm.inf_eq_bot] at both
      have zero : E (x,0)=0 := both
      exact congrArg Prod.fst (E.map_eq_zero_iff.mp zero)
    · rintro rfl
      simpa using jy y
  refine ⟨⟨E,T,fun x y ↦ funext fun i ↦ ?_⟩,marked⟩
  change eval (E (x,y)) (M.outputs i)=eval (I x) (M.outputs i)+T (binarySegre x y) i
  rw [sum,quadric_normalIncrement (M.quadratic i),show eval (J y) (M.outputs i)=0 from congrFun (base _ (jy y)) i,add_zero]
  congr 1
  change (H i*ᵥJ y) ⬝ᵥ I x=_
  rw [split J y,split I x,mulVec_add,mulVec_smul,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,
    smul_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul]
  simp [T,Fintype.linearCombination_apply,binarySegre,Fin.sum_univ_four,w,smul_eq_mul]
  ring

theorem quaternaryBaseFrame_exists {f : ℕ} [NeZero (2:k)] (M : NormalForms k 4 f)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (base : ∀ y∈U,M.mapValue y=0) :
    Nonempty (QuaternaryBaseFrame M) := (quaternaryBaseFrame_marked M U two base).nonempty

namespace QuaternaryBaseFrame
variable {f : ℕ} {M : NormalForms k 4 f}

@[expose] def columns (D : QuaternaryBaseFrame M) (x : Vec k 2) : Vec k 2 →ₗ[k] Vec k f :=
  D.mixed.comp (segreRightMap x)

theorem split_columns (D : QuaternaryBaseFrame M) (x y) :
    M.mapValue (D.source (x,y))=M.mapValue (D.source (x,0))+D.columns x y := D.split x y

/-- The homogeneous closure of the affine plane contains its directions. -/
private theorem homogeneous_span_zero [Infinite k] {d : ℕ} (P : Poly k 4) (hom : P.IsHomogeneous d)
    (V : Submodule k (Vec k 4)) (c : Vec k 4) (van : ∀ w∈V,eval (c+w) P=0) :
    ∀ z∈V ⊔ k ∙ c,eval z P=0 := by
  intro z hz
  obtain ⟨v,hv,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have nz (s : k) (ns : s≠0) : eval (v+s • c) P=0 := by
    have eq : v+s • c=s • (c+s⁻¹ • v) := by rw [smul_add,smul_inv_smul₀ ns,add_comm]
    rw [eq,hom.eval_smul,van _ (V.smul_mem _ hv),mul_zero]
  obtain ⟨f,val,_⟩ := affineLine_polar_evaluation P v c
  have h : Polynomial.X*f=0 := Polynomial.funext fun s ↦ by
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
    by_cases ns : s=0
    · simp [ns]
    · rw [val,nz s ns,mul_zero]
  have zero := (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
  simpa [zero] using (val a).symm

/-- A binary fibre with two independent mixed columns lies in their
linear span when a nonlinear irreducible homogeneous relation holds. -/
theorem centre_mem_columns [IsAlgClosed k] [CharZero k] {M : NormalForms k 4 4} (D : QuaternaryBaseFrame M)
    {P : Poly k 4} {d : ℕ} (hom : P.IsHomogeneous d) (nonlinear : 2≤d) (irr : Irreducible P)
    (rel : ∀ z,eval (M.mapValue z) P=0) (x : Vec k 2) (rank : finrank k (D.columns x).range=2) :
    M.mapValue (D.source (x,0))∈(D.columns x).range := by
  let V := (D.columns x).range
  let c := M.mapValue (D.source (x,0))
  let W := V ⊔ k ∙ c
  have zero (z) (hz : z∈W) : eval z P=0 := homogeneous_span_zero P hom V c (by
    rintro _ ⟨y,rfl⟩
    rw [show c=M.mapValue (D.source (x,0)) from rfl,←D.split_columns]
    exact rel _) z hz
  by_contra outside
  change c∉V at outside
  have bigger : V<W := lt_of_le_of_ne le_sup_left fun eq ↦ outside
    (eq ▸ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self c) : c∈W))
  have lo : 2<finrank k W := rank ▸ Submodule.finrank_lt_finrank_of_lt bigger
  have proper : W≠⊤ := fun eq ↦ irr.ne_zero (MvPolynomial.funext fun z ↦ (zero z (eq ▸ trivial)).trans (map_zero _).symm)
  have hi := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top,finrank_fin_fun] at hi
  have size : finrank k W=3 := by omega
  obtain ⟨L,one,prime,dvd,_⟩ := hyperplaneFactor (n:=3) W size P zero
  have back := (prime.irreducible.associated_of_dvd irr dvd).symm.dvd
  have le := totalDegree_le_of_dvd_of_isDomain back prime.ne_zero
  rw [hom.totalDegree irr.ne_zero,one] at le
  omega

end QuaternaryBaseFrame
end DimensionGrowth
