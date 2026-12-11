/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineConstantAdic
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveFiniteTateTrace

/-! A compatible scalar generator on the geometric line identifies the ordinary
top group with each finite module of the given exponent, naturally for
linear maps and semilinear coefficient reduction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "R" a:arg => ZMod (2^a)
local notation "A" V:arg => AddCommGrpCat.of V
variable (K : Type) [Field K] [IsAlgClosed K] (unit : (2 : K) ≠ 0)
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "C" => constantSheaf (P).smallEtaleTopology Ab
local notation "H" => (C) ⋙ Sheaf.functorH.{0} (P).smallEtaleTopology 2
local notation "j" => parameterLineChart K
local notation "cmp" V:arg => affineLineCompactRestriction K ((C).obj (A V)) 0
local notation "tr" a:arg => closedLineConstantLevelTrace K 2 unit a

private def scalarGenerator (a : ℕ) : (H).obj (A (R a)) :=
  (cmp (R a)) ((tr a).symm 1)

private def vectorMap {m : ℕ} {N : Type} [AddCommGroup N] [Module (ZMod m) N] (x : N) :
    AddCommGrpCat.of (ZMod m) ⟶ A N :=
  AddCommGrpCat.ofHom (LinearMap.toSpanSingleton (ZMod m) N x).toAddMonoidHom

/-- The class of a vector is the image of the scalar generator under the
coefficient map sending one to that vector. -/
@[no_expose] def projectiveLineVectorClass (a : ℕ) (N : Type) [AddCommGroup N] [Module (R a) N] :
    N →+ (H).obj (A N) where
  toFun x := (H).map (vectorMap (m := 2^a) x) (scalarGenerator K unit a)
  map_zero' := by
    have w : vectorMap (m := 2^a) (0 : N) = 0 := by ext t; exact smul_zero t
    rw [w, Functor.map_zero, AddCommGrpCat.zero_apply]
  map_add' x y := by
    have w : vectorMap (m := 2^a) (x+y) =
        vectorMap (m := 2^a) x + vectorMap (m := 2^a) y := by ext t; exact smul_add t x y
    rw [w, Functor.map_add]
    rfl

/-- The vector classes are natural for all linear maps at the given level. -/
theorem projectiveLineVectorClass_map (a : ℕ) {N M : Type} [AddCommGroup N] [AddCommGroup M]
    [Module (R a) N] [Module (R a) M] (f : N →ₗ[R a] M) (x : N) :
    (H).map (AddCommGrpCat.ofHom f.toAddMonoidHom) (projectiveLineVectorClass K unit a N x) =
      projectiveLineVectorClass K unit a M (f x) := by
  have w : vectorMap (m := 2^a) x ≫ AddCommGrpCat.ofHom f.toAddMonoidHom =
      vectorMap (m := 2^a) (f x) := by ext t; exact f.map_smul t x
  have eq := congrArg (fun u ↦ (H).map u (scalarGenerator K unit a)) w
  change (H).map _ ((H).map (vectorMap x) (scalarGenerator K unit a)) = (H).map (vectorMap (f x)) _
  simpa only [CategoryTheory.Functor.map_comp, AddCommGrpCat.comp_apply] using eq

private theorem scalarClass (a : ℕ) (x : R a) : projectiveLineVectorClass K unit a (R a) x =
    (cmp (R a)) ((tr a).symm x) := by
  let φ := projectiveLineVectorClass K unit a (R a)
  let θ := ((tr a).symm.trans (cmp (R a))).toAddMonoidHom
  have one : φ 1 = θ 1 := by
    have w : vectorMap (m := 2^a) (1 : R a) = 𝟙 _ := by ext t; exact mul_one t
    change (H).map _ _ = _
    rw [w, (H).map_id]
    rfl
  have rep : x.val • (1 : R a) = x := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  change φ x = θ x
  rw [← rep, map_nsmul, map_nsmul, one]

private def moduleTopCoordinates (a : ℕ) (N : Type) [AddCommGroup N] [Module (R a) N] [Finite N] :
    (H).obj (A N) ≃+ N :=
  (projectiveTate_finiteTrace K (A N) (2^a) (by simp [unit])
    (fun x ↦ by rw [← Nat.cast_smul_eq_nsmul (R a), ZMod.natCast_self, zero_smul])).addCommGroupIsoToAddEquiv

private theorem freeVectorClasses_surjective (a : ℕ) (I : Type) [Fintype I] :
    Function.Surjective (projectiveLineVectorClass K unit a (I → R a)) := by
  apply (Finite.injective_iff_surjective_of_equiv (moduleTopCoordinates K unit a (I → R a)).symm.toEquiv).mp
  intro x y hxy
  funext i
  let f : (I → R a) →ₗ[R a] R a := LinearMap.proj i
  have w := congrArg (fun z ↦ (H).map (AddCommGrpCat.ofHom f.toAddMonoidHom) z) hxy
  rw [projectiveLineVectorClass_map, projectiveLineVectorClass_map, scalarClass, scalarClass] at w
  exact (tr a).symm.injective ((cmp (R a)).injective w)

/-- For every finite module killed by the prescribed binary power, the top
class construction is bijective. A free presentation and the vanishing of
third cohomology of its kernel give surjectivity. -/
theorem projectiveLineVectorClass_bijective (a : ℕ) (N : Type) [AddCommGroup N] [Module (R a) N] [Finite N] :
    Function.Bijective (projectiveLineVectorClass K unit a N) := by
  classical
  let _ := Fintype.ofFinite N
  let f := Fintype.linearCombination (R a) (fun x : N ↦ x)
  have onto : Function.Surjective f := by
    intro x
    exact ⟨Pi.single x 1,by simp [f, Fintype.linearCombination_apply_single]⟩
  have cover := closedLineFiniteCoefficient_complete_surjective K (2^a) (by simp [unit])
    (ModuleCat.ofHom f) onto
  have surj : Function.Surjective (projectiveLineVectorClass K unit a N) := by
    intro z
    obtain ⟨y,hy⟩ := cover z
    obtain ⟨x,rfl⟩ := freeVectorClasses_surjective K unit a N y
    exact ⟨f x,(projectiveLineVectorClass_map K unit a f x).symm.trans hy⟩
  exact ⟨(Finite.injective_iff_surjective_of_equiv (moduleTopCoordinates K unit a N).symm.toEquiv).mpr surj,surj⟩

local notation "ρ" a:arg => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ a)) (R a)

private theorem scalarGenerator_reduce (a : ℕ) :
    (H).map (AddCommGrpCat.ofHom (ρ a).toAddMonoidHom) (scalarGenerator K unit (a+1)) =
      scalarGenerator K unit a := by
  let x := (tr (a+1)).symm 1
  have w := closedLineConstantLevelTrace_reduce K 2 unit a x
  have hx : closedLineConstantReduction K (pow_dvd_pow 2 a.le_succ) 2 x = (tr a).symm 1 := by
    apply (tr a).injective
    rw [AddEquiv.apply_symm_apply, ← w]
    rw [show (tr (a+1)) x = 1 from (tr (a+1)).apply_symm_apply _, map_one]
  exact (closedLineRestriction_natural K (AddCommGrpCat.ofHom (ρ a).toAddMonoidHom) 0 x).symm.trans
    (congrArg (cmp (R a)) hx)

/-- A semilinear change of precision carries each vector class to the class
of its image, using the actual quotient on the scalar compact group. -/
theorem projectiveLineVectorClass_reduce (a : ℕ) {N M : Type} [AddCommGroup N] [AddCommGroup M]
    [Module (R (a+1)) N] [Module (R a) M] (f : N →+ M)
    (linear : ∀ (c : R (a+1)) (x : N), f (c • x) = (ρ a) c • f x) (x : N) :
    (H).map (AddCommGrpCat.ofHom f) (projectiveLineVectorClass K unit (a+1) N x) =
      projectiveLineVectorClass K unit a M (f x) := by
  let v := vectorMap (m := 2^(a+1)) x
  let w := vectorMap (m := 2^a) (f x)
  let r := AddCommGrpCat.ofHom (ρ a).toAddMonoidHom
  have sq : v ≫ AddCommGrpCat.ofHom f = r ≫ w := by ext c; exact linear c x
  have eq := congrArg (fun u ↦ (H).map u (scalarGenerator K unit (a+1))) sq
  change (H).map _ ((H).map v (scalarGenerator K unit (a+1))) = (H).map w (scalarGenerator K unit a)
  simpa only [CategoryTheory.Functor.map_comp, AddCommGrpCat.comp_apply, r, scalarGenerator_reduce] using eq

end DimensionGrowth.EndpointOrthogonality
