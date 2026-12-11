/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootRadicalPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricTransverseFlag
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian

/-! The two successive radicals at the distinguished hyperplane of the regular quotient count in
eight effective variables in the original coordinates. The Hessian on a pair in the first radical
factors through one normal coordinate. The resulting normal flag gives the determinant estimate
for the second radical. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Normal coordinates for a codimension-two tangent space, with lifts
of the root direction and of a complementary direction. -/
structure PencilRootCoordinates (S : Submodule k (Vec k n)) where
  a : Vec k n
  t : Vec k n
  v : Vec k n
  w : Vec k n
  tangent : (Matrix.of ![a,t]).mulVecLin.ker=S
  root : (Matrix.of ![a,t]) *ᵥ v=![0,1]
  complement : (Matrix.of ![a,t]) *ᵥ w=![1,0]

namespace PencilRootCoordinates

variable {S : Submodule k (Vec k n)} (P : PencilRootCoordinates S)

def firstRadical (F : Poly k n) := restrictedMatrixRadical (hessian F P.v) S
def secondRadical (F : Poly k n) := restrictedMatrixRadical (hessian F P.w) (P.firstRadical F)
def hyperplane := (dotProductEquiv k _ P.a).ker

theorem normalValues :
    P.a ⬝ᵥ P.v=0 ∧ P.t ⬝ᵥ P.v=1 ∧ P.a ⬝ᵥ P.w=1 ∧ P.t ⬝ᵥ P.w=0 :=
  ⟨congrFun P.root 0,congrFun P.root 1,congrFun P.complement 0,congrFun P.complement 1⟩

theorem mem_tangent (x : Vec k n) : x∈S ↔ P.a ⬝ᵥ x=0 ∧ P.t ⬝ᵥ x=0 := by
  conv_lhs => rw [←P.tangent]
  change ((Matrix.of ![P.a,P.t]) *ᵥ x=0) ↔ _
  exact ⟨fun h ↦ ⟨congrFun h 0,congrFun h 1⟩,fun h ↦ funext (fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2)⟩

theorem normal_ne : P.a≠0 := fun h ↦ (zero_ne_one : (0:k)≠1) (by simpa [h] using P.normalValues.2.2.1)

theorem eraseNormals (x : Vec k n) : x-(P.a ⬝ᵥ x) • P.w-(P.t ⬝ᵥ x) • P.v∈S := by
  obtain ⟨av,tv,aw,tw⟩ := P.normalValues
  apply (P.mem_tangent _).mpr
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,av,tv,aw,tw,mul_one,mul_zero,sub_self,sub_zero,and_self]

variable [CharZero k] {F : Poly k n}

/-- On S × S the cubic tensor at any original direction is the
linear combination of the two chosen members with its normal coordinates. -/
theorem tangentPair (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0)
    (z x y : Vec k n) (hx : x∈S) (hy : y∈S) :
    x ⬝ᵥ hessian F z *ᵥ y=(P.a ⬝ᵥ z)*(x ⬝ᵥ hessian F P.w *ᵥ y)+(P.t ⬝ᵥ z)*(x ⬝ᵥ hessian F P.v *ᵥ y) := by
  let d := z-(P.a ⬝ᵥ z) • P.w-(P.t ⬝ᵥ z) • P.v
  have zero : x ⬝ᵥ hessian F d *ᵥ y=0 := (cubicMixedPolar_hessian hom d x y).symm.trans
    (polar_vanishes_on_subspace (polar_vanishes_on_subspace (polar_vanishes_on_subspace van (P.eraseNormals z)) hx) hy 0 S.zero_mem)
  have eq : hessian F d=hessian F z-(P.a ⬝ᵥ z) • hessian F P.w-(P.t ⬝ᵥ z) • hessian F P.v := by
    simp only [d,←cubicHessianMap_apply hom,map_sub,map_smul]
  simp only [eq,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at zero
  linear_combination zero

/-- If one tangent argument belongs to the root radical, all components
of the resulting covector are the same multiple of the original normal. -/
theorem rootMixed (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0)
    {u x : Vec k n} (hu : u∈P.firstRadical F) (hx : x∈S) :
    hessian F x *ᵥ u=(x ⬝ᵥ hessian F P.w *ᵥ u) • P.a := by
  obtain ⟨us,degen⟩ := (mem_restrictedMatrixRadical ..).mp hu
  funext i
  let e : Vec k n := Pi.single i (1:k)
  have eq := (cubicHessian_triple_swap hom x e u).trans (P.tangentPair hom van e x u hx us)
  simpa only [e,single_one_dotProduct,dotProduct_single_one,show x ⬝ᵥ hessian F P.v *ᵥ u=0 from degen x hx,
    mul_zero,add_zero,Pi.smul_apply,smul_eq_mul,mul_comm (P.a i)] using eq

theorem commonRadical_on_root (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0)
    {u : Vec k n} (hu : u∈P.firstRadical F) :
    u∈pencilTangentRadical F S ↔ ∀ x∈S, x ⬝ᵥ hessian F P.w *ᵥ u=0 := by
  rw [mem_pencilTangentRadical]
  refine ⟨fun h x hx ↦ ?_,fun h ↦ ⟨hu.1,fun x hx ↦ by rw [P.rootMixed hom van hu hx,h x hx,zero_smul]⟩⟩
  exact (smul_eq_zero.mp ((P.rootMixed hom van hu hx).symm.trans (h.2 x hx))).resolve_right P.normal_ne

/-- The second radical consists of singular directions. In particular
the cubic restricts to an affine-linear function on each of its cosets. -/
theorem secondRadical_singular (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0) :
    (P.secondRadical F : Set _)⊆singularCone F := by
  intro u hu
  obtain ⟨ur,dead⟩ := (mem_restrictedMatrixRadical ..).mp hu
  apply (cubicHessian_self_zero_iff hom u).mp
  rw [P.rootMixed hom van ur ur.1,show u ⬝ᵥ hessian F P.w *ᵥ u=0 from dead u ur,zero_smul]

/-- The transverse tensor on (V/H) × (R/C)², with its precise original
normal and its rank. No choice of quotient lattice enters the flag. -/
theorem secondRadical_normalFlag (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0) :
    let R := P.firstRadical F
    let D := P.secondRadical F
    normalFlag F D R P.hyperplane (finrank k R-finrank k D) := by
  intro R D
  have two : (2:k)≠0 := by norm_num
  let M := hessian F P.w
  let Q := (2:k)⁻¹ • M
  have kernel (x z : Vec k n) : z ⬝ᵥ Q *ᵥ x=(2:k)⁻¹*(z ⬝ᵥ M *ᵥ x) := by
    simp only [Q,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have size := (dotProductEquiv k _ P.a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr P.normal_ne)
  refine ⟨inf_le_left,fun x hx ↦ ((P.mem_tangent x).mp hx.1).1,size.trans (finrank_fin_fun k),
    P.a,Q,P.normal_ne,(hessian_isSymm F P.w).smul _,rfl,?_,?_,?_⟩
  · intro x hx i
    have e := congrFun ((cubicHessian_mul_self hom x).symm.trans (P.rootMixed hom van hx hx.1)) i
    change (2:k)*eval x (pderiv i F)=(x ⬝ᵥ M *ᵥ x)*P.a i at e
    change eval x (pderiv i F)=(x ⬝ᵥ Q *ᵥ x)*P.a i
    rw [kernel]
    linear_combination (2:k)⁻¹*e
  · ext x
    change x∈restrictedMatrixRadical M R ↔ x∈R ∧ ∀ z∈R, z ⬝ᵥ Q *ᵥ x=0
    rw [mem_restrictedMatrixRadical]
    change (x∈R ∧ ∀ z∈R, z ⬝ᵥ M *ᵥ x=0) ↔ _
    simp only [kernel,mul_eq_zero,inv_ne_zero two,false_or]
  · have h := Submodule.finrank_mono (show D≤R from inf_le_left)
    omega

end PencilRootCoordinates
end DimensionGrowth
