/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeSingletons
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicDirectionBox
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Passing from singleton points of the original cone to its direction
curve in a number-field frame with simultaneous coordinate widths and
coefficient bounds. -/

@[expose] public noncomputable section
open NumberField Module MvPolynomial Matrix
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

/-- An invertible number-field linear change preserves the geometric
smoothness of a homogeneous plane cubic and hence its irreducibility. -/
theorem smoothCubic_frame {G : Poly K 3} (hom : G.IsHomogeneous 3)
    (smooth : singularCone (geometric G) ⊆ {0}) (L : Vec K 3 ≃ₗ[K] Vec K 3) {s : K} (ns : s ≠ 0) :
    let H := s • linearPullback L.toLinearMap G
    H.IsHomogeneous 3 ∧ Irreducible H ∧ singularCone (geometric H) ⊆ {0} := by
  intro H
  let ι := algebraMap K (Alg K)
  let M := L.toLinearMap.toMatrix'.map ι
  have baseUnit : IsUnit L.toLinearMap.toMatrix' := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y eq
    exact L.injective (by simpa only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using eq))
  have unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [show M.det = ι L.toLinearMap.toMatrix'.det from (ι.map_det _).symm]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp baseUnit).map ι)
  have regular : singularCone (linearPullback M.mulVecLin (geometric G)) ⊆ {0} := by
    intro x hx
    obtain ⟨on,ann⟩ := (singular_linearPullback_iff M.mulVecLin (geometric G) x).mp hx
    have surj := Matrix.mulVec_surjective_iff_isUnit.mpr unit
    have deriv (j : Fin 3) := ann (Pi.single j 1) (surj (Pi.single j 1))
    have van : M.mulVecLin x = 0 := smooth ⟨on,fun j ↦ by
      simpa [dot,Pi.single_apply,ite_mul,gradientAt] using deriv j⟩
    exact Matrix.mulVec_injective_iff_isUnit.mpr unit (van.trans M.mulVecLin.map_zero.symm)
  have reg : singularCone (geometric H) ⊆ {0} := by
    simpa [H,geometric,smul_eq_C_mul,linearPullback_baseChange,singularCone,ι,M,ns] using regular
  have hH : H.IsHomogeneous 3 := by
    simpa only [H,smul_eq_C_mul] using (homogeneous_linearPullback L.toLinearMap hom).C_mul s
  have nz : H ≠ 0 := by
    intro eq
    let x : Vec (Alg K) 3 := Pi.single 0 1
    have zero : x = 0 := reg (by simp [eq,geometric,singularCone])
    exact (one_ne_zero : (1:Alg K) ≠ 0) (by simpa [x] using congrFun zero 0)
  have deg := hH.totalDegree nz
  have top := homogeneousComponent_eq_self hH
  have g := smoothTernaryTop_geo deg (by simpa only [smoothTop,atInfinity,deg,top] using reg)
  exact ⟨hH,by simpa only [top] using g.irreducible,reg⟩

/-- A direction in any invertible frame identifies at most one singleton
point, by the defining uniqueness in the original affine box. -/
def framedSingletonDirection {f : Poly K 3} {v : Vec K 3} {B : ℝ}
    (L : Vec K 3 ≃ₗ[K] Vec K 3) (x : coneSingletonPoints f v B) : Point K 3 :=
  Projectivization.mk K (L.symm (x.val-v)) (L.symm.map_ne_zero_iff.mpr (sub_ne_zero.mpr x.property.2.1))

theorem framedSingletonDirection_injective {f : Poly K 3} {v : Vec K 3} {B : ℝ}
    (L : Vec K 3 ≃ₗ[K] Vec K 3) : Function.Injective (framedSingletonDirection (f := f) (v := v) (B := B) L) := by
  intro x y eq
  obtain ⟨s,scale⟩ := (Projectivization.mk_eq_mk_iff' K ..).mp eq
  have back : s • (y.val-v) = x.val-v := L.symm.injective ((L.symm.map_smul s _).trans scale)
  exact Subtype.ext (y.property.2.2 x.val x.property.1.1 (Submodule.mem_span_singleton.mpr ⟨s,back⟩))

/-- The geometry-of-numbers input for the small-weight,
high-vertex, full-span case. Its constants precede the equation and the
box. The requested ternary equation is the original top in the same frame
used for every direction, up to a single scalar. -/
def smallWeightDirectionFrame (K : Type) [Field K] [NumberField K] (A : ℝ) : Prop :=
  ∃ E C₀ : ℝ, 1 ≤ E ∧ 0 < C₀ ∧ ∀ (g : Poly (𝓞 K) 3) (v : Vec K 3) (B : ℝ),
    let f := MvPolynomial.map (algebraMap (𝓞 K) K) g
    2 ≤ B → g.totalDegree = 3 → smoothTop f → largeCoefficients f (B^A) →
    (∀ x, eval x f = eval (x-v) (homogeneousComponent 3 f)) →
    weightedCoefficientHeight g B < B → B^(1/2:ℝ) < Height.mulHeight (Fin.snoc v 1) →
    coneDirectionSpan f v B = ⊤ →
    ∃ (L : Vec K 3 ≃ₗ[K] Vec K 3) (F : Poly (𝓞 K) 3) (s : K) (W : Vec ℝ 3), s ≠ 0 ∧
      MvPolynomial.map (algebraMap (𝓞 K) K) F = s • linearPullback L.toLinearMap (homogeneousComponent 3 f) ∧
      (∀ d, integralWidth (F.coeff d : K) (B^E)) ∧ (∀ i, 0 < W i) ∧ (∏ i, W i) ≤ C₀*B^4 ∧
      ∀ x ∈ coneSingletonPoints f v B, ∃ (z : Vec (𝓞 K) 3) (a : K), a ≠ 0 ∧
        (algebraMap (𝓞 K) K) ∘ z = a • L.symm (x-v) ∧ ∀ i, integralWidth (z i : K) (W i)

/-- The original singleton estimate follows from the frame, with the
good-prime choice, geometric base change and direction injection included. -/
theorem smallWeightSingletons_of_frame (good : Claim.goodReduction) (K : Type) [Field K] [NumberField K]
    {A ε : ℝ} (hε : 0 < ε) (frame : smallWeightDirectionFrame K A) :
    smallWeightSingletonEstimate K A ε := by
  classical
  obtain ⟨E,C₀,hE,hC₀,selectFrame⟩ := frame
  obtain ⟨C,hC,count⟩ := smoothCubic_directionBox good K E C₀ hE hC₀
  refine ⟨C,hC,?_⟩
  intro g v B f hB deg top coeff translated weight height span
  obtain ⟨L,F,s,W,ns,eq,size,pos,width,represent⟩ :=
    selectFrame g v B hB deg top coeff translated weight height span
  let ι := algebraMap (𝓞 K) K
  let G := homogeneousComponent 3 f
  have df : f.totalDegree = 3 := by
    simpa only [f,totalDegree,support_map_of_injective g RingOfIntegers.coe_injective] using deg
  have smooth : singularCone (geometric G) ⊆ {0} := by simpa only [G,smoothTop,atInfinity,df] using top
  obtain ⟨hom,irr,reg⟩ := smoothCubic_frame (homogeneousComponent_mem 3 f) smooth L ns
  rw [← eq] at hom irr reg
  have hF : F.IsHomogeneous 3 := by
    intro d hd
    apply hom (d := d)
    rw [coeff_map]
    exact (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hd
  let Z := coneSingletonPoints f v B
  have fin : Z.Finite := (zeroBox_finite f B (by linarith)).subset fun x hx ↦ hx.1
  let := fin.fintype
  let dir := framedSingletonDirection (f := f) (v := v) (B := B) L
  let S := Finset.univ.image dir
  have reaches (p : S) : ∃ x : Z, dir x = p.val := by
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp p.property
    exact ⟨x,eq⟩
  choose x lands using reaches
  have lift (p : S) : ∃ b : Kˣ, (b:K) • L.symm ((x p).val-v) = p.val.rep := by
    obtain ⟨b,hb⟩ := Projectivization.exists_smul_eq_mk_rep K (L.symm ((x p).val-v))
      (L.symm.map_ne_zero_iff.mpr (sub_ne_zero.mpr (x p).property.2.1))
    exact ⟨b,hb.trans (congrArg Projectivization.rep (lands p))⟩
  have on (p : S) : p.val ∈ hypersurface (MvPolynomial.map ι F) := by
    obtain ⟨b,hb⟩ := lift p
    change eval p.val.rep _ = 0
    rw [← hb,hom.eval_smul,eq,smul_eq_C_mul,map_mul,eval_C,eval_linearPullback,LinearEquiv.coe_toLinearMap,L.apply_symm_apply,
      ← translated,(x p).property.1.2,mul_zero,mul_zero]
  have reps (p : S) : ∃ z : Vec (𝓞 K) 3, (∃ a : K, a ≠ 0 ∧ ι ∘ z = a • p.val.rep) ∧
      ∀ i, integralWidth (z i : K) (W i) := by
    obtain ⟨b,hb⟩ := lift p
    obtain ⟨z,a,na,hz,hs⟩ := represent (x p).val (x p).property
    refine ⟨z,⟨a/(b:K),div_ne_zero na b.ne_zero,?_⟩,hs⟩
    rw [← hb,smul_smul,div_mul_cancel₀ _ b.ne_zero]
    exact hz
  have num := count B hB F W hF irr reg size pos width S on reps
  have same : S.card = Z.ncard := by
    rw [show S = Finset.univ.image dir from rfl,Finset.card_image_of_injective _
      (framedSingletonDirection_injective L),Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [same] at num
  exact ⟨fin,num.trans (mul_le_mul_of_nonneg_left ((Real.rpow_one B).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))) hC.le)⟩

end DimensionGrowth
