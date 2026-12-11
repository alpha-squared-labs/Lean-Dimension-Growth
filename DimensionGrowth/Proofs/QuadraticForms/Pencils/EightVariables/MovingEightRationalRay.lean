/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayTransport
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBasePointCoordinates
import Mathlib.Tactic

/-! Residue-field normal and binary frames for every rational projective
direction, including the radical axis at a singular binary member. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.MovingEightRayFrame
open MovingEightPair
variable {k : Type} [Field k]

private theorem moveVector (v w : Vec k 2) (nv : v≠0) (nw : w≠0) : ∃ e : Vec k 2 ≃ₗ[k] Vec k 2, e v=w := by
  let U := LinearEquiv.toSpanNonzeroSingleton k _ v nv
  let W := LinearEquiv.toSpanNonzeroSingleton k _ w nw
  obtain ⟨e,ext⟩ := Submodule.exists_linearEquiv_restrict_eq (U.symm.trans W)
  have eq : ((W 1).val : Vec k 2)=e (U 1).val := by simpa only [LinearEquiv.trans_apply,U.symm_apply_apply] using ext (U 1)
  exact ⟨e,by simpa [U,W] using eq.symm⟩

theorem normalBasis (γ : Point k 2) : ∃ N : Vec k 2 ≃ₗ[k] Vec k 2, N ![1,0]=γ.rep :=
  moveVector _ _ (fun zero ↦ one_ne_zero (congrFun zero 0)) γ.rep_ne_zero

theorem binaryBasis (M : Mat k 2) (sym : M.IsSymm) : ∃ W : Vec k 2 ≃ₗ[k] Vec k 2,
    M.det=0 → ∀ j,gram W M 1 j=0 := by
  by_cases deg : M.det=0
  swap
  · exact ⟨LinearEquiv.refl _ _,fun h ↦ False.elim (deg h)⟩
  obtain ⟨w,nw,kill⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr deg
  obtain ⟨W,axis⟩ := moveVector ![0,1] w (fun zero ↦ one_ne_zero (congrFun zero 1)) nw
  have coord : Pi.single 1 (1:k)=(![0,1] : Vec k 2) := by funext i; fin_cases i <;> simp
  have col : (gram W M) *ᵥ Pi.single 1 1=0 := by
    rw [gram,←mulVec_mulVec,←mulVec_mulVec,LinearMap.toMatrix'_mulVec,coord]
    change _ *ᵥ (M *ᵥ W ![0,1])=0
    rw [axis,kill,mulVec_zero]
  rw [mulVec_single_one] at col
  exact ⟨W,fun _ j ↦ ((gram_sym W M sym).apply j 1).trans (congrFun col j)⟩

def normalBasisOf (γ : Point k 2) := Classical.choose (normalBasis γ)
def binaryBasisOf (P : Pencil k 2) (γ : Point k 2) :=
  Classical.choose (binaryBasis (P.matrix γ.rep) ((P.sym₀.smul _).add (P.sym₁.smul _)))

theorem normalBasisOf_axis (γ : Point k 2) : normalBasisOf γ ![1,0]=γ.rep := Classical.choose_spec (normalBasis γ)

theorem gram_rank (W : Vec k 2 ≃ₗ[k] Vec k 2) (M : Mat k 2) : (gram W M).rank=M.rank := by
  have inj : Function.Injective (W.toLinearMap.toMatrix' *ᵥ ·) := fun x y h ↦
    W.injective (by simpa only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using h)
  have unit := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp inj)
  rw [gram,rank_mul_eq_left_of_isUnit_det _ _ unit,rank_mul_eq_right_of_isUnit_det _ _ (by rwa [det_transpose])]

theorem preserves_regular (N W : Vec k 2 ≃ₗ[k] Vec k 2) (P : Pencil k 2) (reg : P.regular) : (pencil N W P).regular := by
  obtain ⟨t,nt⟩ := reg
  exact ⟨N.symm t,by rw [pencil_matrix,gram_det,N.apply_symm_apply]; exact nt⟩

theorem preserves_minRank (N W : Vec k 2 ≃ₗ[k] Vec k 2) (P : Pencil k 2) (r : ℕ) (rank : P.minRank r) :
    (pencil N W P).minRank r := by
  intro t nt
  rw [pencil_matrix,gram_rank]
  exact rank _ (fun zero ↦ nt (N.map_eq_zero_iff.mp zero))

theorem baseForm_ne (N : Vec k 2 ≃ₗ[k] Vec k 2) (H : Poly k 2) (nz : H≠0) : baseForm N H≠0 :=
  fun zero ↦ nz ((pullbackEquiv_injective N) (zero.trans (map_zero _).symm))

theorem adaptedMember (P : Pencil k 2) (γ : Point k 2) :
    let Q := pencil (normalBasisOf γ) (binaryBasisOf P γ) P
    Q.M₀.rank=(P.matrix γ.rep).rank ∧
    (Q.M₀.det≠0 ↔ (P.matrix γ.rep).det≠0) ∧
    (Q.M₀.det=0 → ∀ j,Q.M₀ 1 j=0) := by
  intro Q
  have eq : Q.M₀=gram (binaryBasisOf P γ) (P.matrix γ.rep) := by
    change gram _ (P.matrix (normalBasisOf γ ![1,0]))=_
    rw [normalBasisOf_axis]
  rw [eq]
  refine ⟨gram_rank ..,gram_det ..,fun zero ↦ ?_⟩
  have deg : (P.matrix γ.rep).det=0 := by by_contra nd; exact (gram_det _ _).mpr nd zero
  exact Classical.choose_spec (binaryBasis (P.matrix γ.rep) ((P.sym₀.smul _).add (P.sym₁.smul _))) deg

/-- Compose the original endpoint chart with the chosen ray chart. This
also identifies the transpose acting on the original Fourier covector. -/
theorem endpoint_chart {f t : ℕ} (E : Endpoint k 8 f t) (e : Vec k 8 ≃ₗ[k] Vec k 8)
    (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (γ : Point k 2)
    (given : ∀ a y,eval (e (Fin.append a y)) E.F=dot a (output b H y)+remainder P y)
    (mask : ∀ x,geomGrid E.openSet (e x) ↔ onOpen P H (back (m:=3) x)) :
    let N := normalBasisOf γ
    let W := binaryBasisOf P γ
    let T := ambient N W
    let e' := T.trans e
    (∀ a y,eval (e' (Fin.append a y)) E.F=dot a (output (movingOutput N b) (baseForm N H) y)+remainder (pencil N W P) y) ∧
    (∀ x,geomGrid E.openSet (e' x) ↔ onOpen (pencil N W P) (baseForm N H) (back (m:=3) x)) ∧
    (∀ h,e'.symm h=T.symm (e.symm h)) ∧
    (∀ l,quotientFourierFrequency e'.toLinearMap l=transpose T (quotientFourierFrequency e.toLinearMap l)) := by
  intro N W T e'
  refine ⟨?_,?_,fun _ ↦ rfl,?_⟩
  · intro a y
    have frame := model N W (linearPullback e.toLinearMap E.F) P b H
      (fun v s ↦ (eval_linearPullback ..).trans (given v s)) a y
    change eval (e ((ambient N W) (Fin.append a y))) E.F=_
    simpa only [eval_linearPullback,LinearEquiv.coe_toLinearMap] using frame
  · intro x
    have tail : back (m:=3) (T x)=tailFrame N W (back (m:=3) x) :=
      funext (Fin.append_right (headFrame N (front (m:=3) (n:=5) x)) (tailFrame N W (back (m:=3) (n:=5) x)))
    exact (mask (T x)).trans (by rw [tail,onOpen_iff])
  · intro l
    apply (dotProductEquiv k (Fin 8)).injective
    apply LinearMap.ext; intro x
    change dot (quotientFourierFrequency e'.toLinearMap l) x=dot (transpose T _) x
    rw [quotientFourierFrequency_dot,transpose_dot,quotientFourierFrequency_dot]; rfl

variable [Fintype k]

/-- Every rational projective direction has its actual original scalar
sum in the adapted normal frame and, when needed, the adapted binary
radical frame. The scalar and the original additive character are fixed. -/
theorem rationalRay_eq (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) (γ : Point k 2) :
    let N := normalBasisOf γ
    let W := binaryBasisOf P γ
    let e := ambient N W
    oneRaySum ψ F P b H h l γ=MovingEightSingularDirection.raySlicedSum ψ (linearPullback e.toLinearMap F)
      (pencil N W P) (movingOutput N b) (baseForm N H) (e.symm h) (transpose e l) :=
  oneRaySum_eq _ _ γ (normalBasisOf_axis γ) ψ F P b H h l

end DimensionGrowth.MovingEightRayFrame
