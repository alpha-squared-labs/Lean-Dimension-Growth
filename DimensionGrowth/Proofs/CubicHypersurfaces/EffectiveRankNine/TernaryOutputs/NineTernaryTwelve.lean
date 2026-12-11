/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryRectangularCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.LinearQuotientCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLinear
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBaseWeights
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext

/-! The complete ternary alternative of the twelve-coordinate
nine-effective-variable case. The exceptional quadratic is treated
as a proper intersection in the original twelve-coordinate box. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- A ground-field quotient whose three light partial variables and two
middle variables satisfy the widths required for the ternary estimate. -/
def nineTernaryArithmeticFrame {K : Type} [Field K] [NumberField K] (F : Poly K 12) (A : ℝ) : Prop :=
  ∃ (G : Poly K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)),quotientFrame F A G w ∧
    (∀ i : Fin 3,w (σ (i.castAdd 6))≤1/19) ∧ (∀ i : Fin 2,w (σ ((Fin.natAdd 3 i).castAdd 4))≤1/2) ∧
    (∀ i : Fin 4,1/2<w (σ (Fin.natAdd 5 i))) ∧ nineTernaryHeavyPartials G σ

/-- In twelve original coordinates the ternary heavy alternative satisfies
the sharp exponent ten, with a constant uniform in all coefficients
and in the chosen quotient map. -/
theorem nineTernary_twelveSharp (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1≤A) :
    sharp K 12 (fun F B ↦ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F B ∧ nineTernaryArithmeticFrame F A) := by
  classical
  let idCoord := LinearEquiv.refl K (Vec K 12)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  let D := A*M*A
  have unit : 1≤D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hM) hA
  have ap := zero_lt_one.trans_le hA
  have mp := zero_lt_one.trans_le hM
  obtain ⟨c,pc,regular⟩ := nineTernary_regularBox pub quad K D unit
  obtain ⟨e,pe,cut⟩ := quotientIntersectionBox boxes K 12
  obtain ⟨b,hb,fibres⟩ := longVertexFibreBounds lattice K 12
  let C := e*M^10+c*(b*M^3)
  have bp := zero_lt_one.trans_le hb
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  rintro F geo B big ⟨low,free,G,w,σ,⟨L,sur,values,weights,_,image⟩,light,middle,high,system⟩
  have bo : 1≤B := by linarith
  have pos := zero_lt_one.trans_le bo
  have scale := one_le_mul_of_one_le_of_one_le hM bo
  have g := surjectiveQuotient_geoForm L sur geo values
  obtain ⟨P,np,hp,count⟩ := regular G w σ g.1 weights high system
  let lightIndex (j : Fin 3) := σ (j.castAdd 6)
  let E := rename lightIndex P
  have inj : Function.Injective lightIndex := σ.injective.comp (Fin.castAdd_injective 3 6)
  have ne : E≠0 := fun z ↦ np (rename_injective _ inj (z.trans (map_zero _).symm))
  have eHom : E.IsHomogeneous 2 := hp.rename_isHomogeneous
  have proper : ¬geometric G∣geometric E := by
    have ng : geometric E≠0 := (map_ne_zero_iff _ (map_injective _ (algebraMap K (Alg K)).injective)).mpr ne
    intro divides
    have le := totalDegree_le_of_dvd_of_isDomain divides ng
    have dg := (g.1.map (algebraMap K (Alg K))).totalDegree g.2.ne_zero
    have de := (eHom.map (algebraMap K (Alg K))).totalDegree ng
    change (geometric G).totalDegree=3 at dg
    change (geometric E).totalDegree=2 at de
    omega
  have exc := cut 9 L F G E sur values geo (eHom.totalDegree_le.trans (by decide)) proper (M*B) scale
  have height : 0≤coeffHeight F := (Height.mulHeight_pos _).le
  let T (i : Fin 9) := A*(M*B)*(A*coeffHeight F)^(w i)
  have widths (i : Fin 9) (r : ℝ) (le : w i≤r) :
      T i≤D*B^(1+19/25*r) := by
    have base : 1≤B^(19/25:ℝ) := Real.one_le_rpow bo (by norm_num)
    have aa : A^(w i)≤A := (Real.rpow_le_rpow_of_exponent_le hA (weights.1 i).2).trans_eq (Real.rpow_one A)
    have ff : (coeffHeight F)^(w i)≤(B^(19/25:ℝ))^r := (Real.rpow_le_rpow (Height.mulHeight_pos _).le
      low (weights.1 i).1).trans (Real.rpow_le_rpow_of_exponent_le base le)
    have product := mul_le_mul aa ff (Real.rpow_nonneg (Height.mulHeight_pos _).le _) ap.le
    calc
      _ = A*(M*B)*(A^(w i)*(coeffHeight F)^(w i)) := by dsimp only [T]; rw [Real.mul_rpow ap.le height]
      _ ≤ A*(M*B)*(A*(B^(19/25:ℝ))^r) := mul_le_mul_of_nonneg_left product (by positivity)
      _ = _ := by rw [← Real.rpow_mul pos.le,Real.rpow_add pos,Real.rpow_one]; dsimp only [D]; ring
  have q := nineTernary_rectangularCount σ G P T _ _ _ _ (fun i ↦ by
    simpa only [show (1:ℝ)+19/25*(1/19)=26/25 by norm_num] using widths _ _ (light i))
    (fun i ↦ by simpa only [show (1:ℝ)+19/25*(1/2)=69/50 by norm_num] using widths _ _ (middle i))
    (fun i ↦ by simpa only [mul_one,show (1:ℝ)+19/25=44/25 by norm_num] using widths _ 1 (weights.1 _).2) (count B bo)
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have rk : finrank K L.ker=3 := by omega
  have long := quotientKernel_firstMinimum_of_shortFree L values (by omega) (A:=1) (B:=B) (by simpa using free) le_rfl pos.le
  have raw := quotientBox_by_fibres F G E L sur values (image (M*B) scale) exc q (by positivity : 0≤b*M^3)
    (fun z ↦ by simpa using fibres _ 0 3 (by simpa using rk) z M B hM bo long)
  have identity : linearPullback idCoord.toLinearMap F=F := MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)
  have proj := transfer F geo.1 B bo
  rw [identity] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (raw.2.trans ?_)⟩
  norm_num only [Nat.cast_ofNat,show (12:ℝ)-2=10 by norm_num,Real.rpow_ofNat,add_zero]
  dsimp only [C]
  ring_nf
  rfl

end DimensionGrowth
