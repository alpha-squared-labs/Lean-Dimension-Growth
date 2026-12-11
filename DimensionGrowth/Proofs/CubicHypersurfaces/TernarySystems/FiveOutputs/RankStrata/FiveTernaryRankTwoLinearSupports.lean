/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The binary plane imposes four independent linear conditions in
the sixteen joined coordinates of a rank-two centre. Vanishing of
either base vector, or of the adjusted binary twisting covector,
imposes two more conditions there. All tests are fixed over the
summation field, before choosing an additive character. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem rankTwoTests (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (Ω : Vec k 3 →ₗ[k] Vec k 2) :
    ∃ L : Vec k 16 →ₗ[k] Vec k 10, Function.Surjective L ∧
      ∀ (c : Vec k 5) (w p : Vec k 3) (v : Vec k 5),
        L (Fin.append (Fin.append c w) (Fin.append p v)) =
        Fin.append (Fin.append (S p) (T v)) (binaryPlaneFront (rankTwoDualFrame T c) + Ω p) := by
  let head (m n : ℕ) := LinearMap.funLeft k k (Fin.castAdd n : Fin m → Fin (m+n))
  let tail (m n : ℕ) := LinearMap.funLeft k k (Fin.natAdd m : Fin n → Fin (m+n))
  let join (m n : ℕ) := (splitEndpointCoordinates k m n).symm.toLinearMap
  let p := (head 3 5).comp (tail 8 8)
  let v := (tail 3 5).comp (tail 8 8)
  let c := (head 5 3).comp (head 8 8)
  let A := (join 3 5).comp ((S.toLinearMap.comp p).prod (T.toLinearMap.comp v))
  let J := ((head 2 3).comp (rankTwoDualFrame T).toLinearMap).comp c + Ω.comp p
  let L := (join 8 2).comp (A.prod J)
  have first {m n : ℕ} (x : Vec k m) (y : Vec k n) : head m n (Fin.append x y)=x :=
    funext (Fin.append_left x y)
  have last {m n : ℕ} (x : Vec k m) (y : Vec k n) : tail m n (Fin.append x y)=y :=
    funext (Fin.append_right x y)
  have read (c₀ : Vec k 5) (w₀ p₀ : Vec k 3) (v₀ : Vec k 5) :
      L (Fin.append (Fin.append c₀ w₀) (Fin.append p₀ v₀)) =
        Fin.append (Fin.append (S p₀) (T v₀)) (binaryPlaneFront (rankTwoDualFrame T c₀)+Ω p₀) := by
    let z := Fin.append (Fin.append c₀ w₀) (Fin.append p₀ v₀)
    change Fin.append (Fin.append (S (head 3 5 (tail 8 8 z))) (T (tail 3 5 (tail 8 8 z))))
      (head 2 3 (rankTwoDualFrame T (head 5 3 (head 8 8 z))) + Ω (head 3 5 (tail 8 8 z))) = _
    simp only [z, first, last]
    have take (u : Vec k 5) : head 2 3 u = binaryPlaneFront u := funext fun i ↦ by fin_cases i <;> rfl
    rw [take]
  refine ⟨L, ?_, read⟩
  intro z
  let y : Vec k (3+5) := front (n := 2) z
  let p₀ := S.symm (front y)
  let v₀ := T.symm (back y)
  let d : Vec k 2 := back (m := 8) z - Ω p₀
  let c₀ := (rankTwoDualFrame T).symm (Fin.append (m:=2) (n:=3) d (0 : Vec k 3))
  refine ⟨Fin.append (Fin.append c₀ (0:Vec k 3)) (Fin.append p₀ v₀), ?_⟩
  rw [read]
  simp only [p₀, v₀, c₀, LinearEquiv.apply_symm_apply]
  have recover : binaryPlaneFront (n:=3) (Fin.append (m:=2) (n:=3) d (0:Vec k 3))=d := funext
    (fun i ↦ by fin_cases i <;> rfl)
  rw [recover, show d+Ω p₀ = back (m:=8) z from sub_add_cancel ..,
    show Fin.append (front y : Vec k 3) (back y : Vec k 5)=y from Fin.append_castAdd_natAdd]
  exact Fin.append_castAdd_natAdd

private theorem rankTwoCoordinateKernel {j : ℕ} (ids : Fin j → Fin 10) (indep : Function.Injective ids)
    (L : Vec k 16 →ₗ[k] Vec k 10) (onto : Function.Surjective L) :
    ∃ Z : Set (Vec (Alg k) 16), complexity Z 34 ∧ dimAtMost Z (16-j : ℕ) ∧
      ∀ z : Vec k 16, (∀ i, L z (ids i)=0) → geomGrid Z z := by
  let A := (LinearMap.funLeft k k ids).comp L
  have aug : Function.Surjective A :=
    (LinearMap.funLeft_surjective_of_injective k k ids indep).comp onto
  let J := (A.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have sur := geometricQuotient_surjective A aug
  have dim := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_fin_fun, finrank_fin_fun] at dim
  refine ⟨J.ker, quadricZeroCentre_linearSpace_complexity J.ker,
    Or.inr ⟨_, subspace_affineDim J.ker, by exact_mod_cast (show finrank (Alg k) J.ker≤16-j by omega)⟩,
    fun z zero ↦ ?_⟩
  change J (extendVec _ z) = 0
  rw [show J (extendVec _ z)=_ from geometricQuotient_extendVec A z, show A z=0 from funext zero]
  exact funext fun _ ↦ map_zero _

/-- In the adapted joint coordinates `(c,w,p,v)`, the special plane
has dimension at most twelve. Its three exceptional linear subsets
have union of dimension at most ten. Both complexity bounds are
independent of the ground field and the chosen frames and shear. -/
theorem fiveTernary_rankTwo_linearSupports (S : Vec k 3 ≃ₗ[k] Vec k 3)
    (T : Vec k 5 ≃ₗ[k] Vec k 5) (Ω : Vec k 3 →ₗ[k] Vec k 2) :
    ∃ U V : Set (Vec (Alg k) 16), complexity U 34 ∧ dimAtMost U 12 ∧
      complexity V 102 ∧ dimAtMost V 10 ∧
      ∀ (c : Vec k 5) (w p : Vec k 3) (v : Vec k 5),
        (S p) 2=0 → binaryPlaneFrequency (T v) →
        let z := Fin.append (Fin.append c w) (Fin.append p v)
        geomGrid U z ∧ (p=0 ∨ v=0 ∨ binaryPlaneFront (rankTwoDualFrame T c)+Ω p=0 → geomGrid V z) := by
  obtain ⟨L, onto, read⟩ := rankTwoTests S T Ω
  obtain ⟨U, cu, du, hit⟩ := rankTwoCoordinateKernel (![2,5,6,7] : Fin 4 → Fin 10) (by decide) L onto
  obtain ⟨P, cp, dp, hp⟩ := rankTwoCoordinateKernel (![2,5,6,7,0,1] : Fin 6 → Fin 10) (by decide) L onto
  obtain ⟨V, cv, dv, hv⟩ := rankTwoCoordinateKernel (![2,5,6,7,3,4] : Fin 6 → Fin 10) (by decide) L onto
  obtain ⟨A, ca, da, ha⟩ := rankTwoCoordinateKernel (![2,5,6,7,8,9] : Fin 6 → Fin 10) (by decide) L onto
  refine ⟨U, P∪V∪A, cu, du, complexity_union_add (complexity_union_add cp cv) ca,
    dimAtMost_union (dimAtMost_union dp dv) da, ?_⟩
  intro c w p v sp sv
  obtain ⟨s₂, s₃, s₄⟩ := sv
  constructor
  · apply hit
    intro i
    rw [read]
    fin_cases i <;> first | exact sp | exact s₂ | exact s₃ | exact s₄
  rintro (zp | zv | adjusted)
  · left; left
    apply hp
    intro i
    rw [read]
    have vanished : S p=0 := by rw [zp, map_zero]
    fin_cases i <;> first | exact sp | exact s₂ | exact s₃ | exact s₄ | exact congrFun vanished 0 | exact congrFun vanished 1
  · left; right
    apply hv
    intro i
    rw [read]
    have vanished : T v=0 := by rw [zv, map_zero]
    fin_cases i <;> first | exact sp | exact s₂ | exact s₃ | exact s₄ | exact congrFun vanished 0 | exact congrFun vanished 1
  · right
    apply ha
    intro i
    rw [read]
    fin_cases i <;> first | exact sp | exact s₂ | exact s₃ | exact s₄ | exact congrFun adjusted 0 | exact congrFun adjusted 1

end DimensionGrowth
