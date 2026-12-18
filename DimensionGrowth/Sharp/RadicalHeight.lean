/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineOffAxisCubeCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineDoubleRootCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineSquarefreeCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineAxisCubeCount
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineMiddle
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineRadicalAllHeights
public import DimensionGrowth.Sharp.KernelFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineZeroCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFrameFlag
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineKernelCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineModelDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineSeparatedCube
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FiveSingleLineRadicalAllHeights. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


open Height FiveSingleLine

theorem smallPrice {n : ℕ} (hn : 10≤n) {a b B f s v : ℝ}
    (ha : 1≤a) (hb : 1≤b) (big : 1≤B) (hf : 0≤f) (hs : 0≤s)
    (height : s^3*v≤a*f^9) (vertex : B^(n-9)≤b*v) (low : f≤B^(15199/20000:ℝ)) :
    s≤(a*b)*B^(((n:ℝ)-6)/2-2*slack) := by
  have hp := zero_lt_one.trans_le big
  have unit := one_le_mul_of_one_le_of_one_le ha hb
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (mul_nonneg (zero_le_one.trans unit) (Real.rpow_nonneg hp.le _))
  apply (mul_le_mul_iff_left₀ (pow_pos hp (n-9))).mp
  have en : (15199/20000:ℝ)*9≤(((n:ℝ)-6)/2-2*slack)*3+(n-9:ℕ) := by
    rw [Nat.cast_sub (by omega : 9≤n)]
    have dim : (10:ℝ)≤n := by exact_mod_cast hn
    unfold slack; linarith
  have exp : (B^(15199/20000:ℝ))^9≤(B^(((n:ℝ)-6)/2-2*slack))^3*B^(n-9) := by
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,←Real.rpow_natCast B (n-9),←Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le big en
  calc
    s^3*B^(n-9) ≤ s^3*(b*v) := mul_le_mul_of_nonneg_left vertex (pow_nonneg hs _)
    _ = b*(s^3*v) := by ring
    _ ≤ b*(a*f^9) := mul_le_mul_of_nonneg_left height (zero_le_one.trans hb)
    _ ≤ (a*b)*((B^(((n:ℝ)-6)/2-2*slack))^3*B^(n-9)) := by
        rw [←mul_assoc,mul_comm b a]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hf low 9).trans exp) (zero_le_one.trans unit)
    _ ≤ (a*b)^3*((B^(((n:ℝ)-6)/2-2*slack))^3*B^(n-9)) := by
        apply mul_le_mul_of_nonneg_right (le_self_pow₀ unit (by decide))
        positivity
    _ = _ := by rw [mul_pow];ring

private theorem largePrice {n : ℕ} (hn : 10≤n) {b c B f s v : ℝ} (hb : 1≤b) (hc : 1≤c)
    (big : 1≤B) (hf : 0≤f) (hs : 0≤s) (height : s^8*v^3≤c*f^25) (long : B^(n-9)≤b*v)
    (low : f≤B^(15199/20000:ℝ)) : s≤(c*b^3)*B^(((n:ℝ)-6)/2-2*slack) := by
  have bp := zero_lt_one.trans_le big
  have unit := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hb (n:=3))
  have exponent : (15199/20000:ℝ)*25≤(((n:ℝ)-6)/2-2*slack)*8+(n-9:ℕ)*3 := by
    rw [Nat.cast_sub (by omega : 9≤n)]
    have dim : (10:ℝ)≤n := by exact_mod_cast hn
    unfold slack; linarith
  have power : f^25≤(B^(((n:ℝ)-6)/2-2*slack))^8*(B^(n-9))^3 := by
    apply (pow_le_pow_left₀ hf low 25).trans
    rw [←Real.rpow_natCast B (n-9),←Real.rpow_mul_natCast bp.le,←Real.rpow_mul_natCast bp.le,
      ←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp]
    exact Real.rpow_le_rpow_of_exponent_le big exponent
  apply le_of_pow_le_pow_left₀ (by decide : 8≠0) (mul_nonneg (zero_le_one.trans unit) (Real.rpow_nonneg bp.le _))
  apply (mul_le_mul_iff_left₀ (pow_pos (pow_pos bp (n-9)) 3)).mp
  calc s^8*(B^(n-9))^3 ≤ s^8*(b*v)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg bp.le _) long _) (pow_nonneg hs _)
       _ = b^3*(s^8*v^3) := by ring
       _ ≤ b^3*(c*f^25) := mul_le_mul_of_nonneg_left height (pow_nonneg (zero_le_one.trans hb) _)
       _ = (c*b^3)*f^25 := by ring
       _ ≤ (c*b^3)*((B^(((n:ℝ)-6)/2-2*slack))^8*(B^(n-9))^3) := mul_le_mul_of_nonneg_left power (zero_le_one.trans unit)
       _ ≤ (c*b^3)^8*((B^(((n:ℝ)-6)/2-2*slack))^8*(B^(n-9))^3) := mul_le_mul_of_nonneg_right (le_self_pow₀ unit (by decide)) (by positivity)
       _ = _ := by ring


theorem radicalPrice (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ A ≥ (1:ℝ), ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → singularCodim F 3 →
      fiveSingleLineRadicalModel (geometric F) → 1 ≤ B → coeffHeight F ≤ B^(15199/20000:ℝ) →
      shortFree F B → ∃ D H, SingularKernelFibres F D H 4 ∧ planeHeight D ≤ A*B^(((n:ℝ)-6)/2-2*slack) := by
  obtain ⟨a,ha,zero⟩ := zeroRestriction_kernelHeight K n
  obtain ⟨b,hb,vertex⟩ := shortFree_vertexHeight K n
  obtain ⟨d,hd,square⟩ := squarefreeRestriction_kernelHeight K n
  obtain ⟨u,hu,axis⟩ := axisCubeRestriction_kernelHeight K n
  obtain ⟨l,hl,double⟩ := doubleRoot_kernelHeight K n
  obtain ⟨w,hw,off⟩ := offAxisCubeRestriction_kernelHeight K n
  let m := a+d+u+l
  have hm : 1 ≤ m := by unfold m; linarith
  refine ⟨max (m*b) (w*b^3),(one_le_mul_of_one_le_of_one_le hm hb).trans (le_max_left ..),?_⟩
  intro F B geo cod shape big low free
  have ground := radicalModel_descend F geo.1 cod shape
  have eff := fiveSingleLineRadicalModel_effective ground
  have long := vertex F 1 B le_rfl (zero_le_one.trans big) (by simpa using free)
  rw [eff] at long
  obtain ⟨G,cubic,smooth,L,sur,form⟩ := ground
  let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
  have flag := frameFlag geo.1 cubic L sur form
  obtain ⟨H,geom⟩ := flag.kernelFibres geo.1 eff
  refine ⟨N.ker,H,geom,?_⟩
  have fp : 0 < coeffHeight F := mulHeight_pos _
  have sp : 0 < planeHeight N.ker := mulHeight_pos _
  have bp := zero_lt_one.trans_le big
  have pay {k : ℝ} (bound : k ≤ m)
      (price : planeHeight N.ker^3*planeHeight (kernelSpace F) ≤ k*coeffHeight F^9) :
      planeHeight N.ker ≤ max (m*b) (w*b^3)*B^(((n:ℝ)-6)/2-2*slack) :=
    (smallPrice hn hm hb big fp.le sp.le
      (price.trans (mul_le_mul_of_nonneg_right bound (by positivity))) long low).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  by_cases van : binaryRestriction G=0
  · exact pay (show a ≤ m by unfold m; linarith) (zero F G L geo.1 cubic smooth sur form van)
  by_cases sf : Squarefree (geometric (binaryRestriction G))
  · apply pay (show d ≤ m by unfold m; linarith)
    apply (square F G L geo.1 cubic smooth sur form sf).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [←Real.rpow_natCast (coeffHeight F) 9]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_mulHeight _) (by norm_num)
  by_cases cube : binaryCubeRestriction G
  · obtain ⟨c,y,nc,ny,pure⟩ := cube
    rcases linearCube_cases nc ny pure with on | away
    · exact pay (show u ≤ m by unfold m; linarith) (axis F G L geo.1 cubic smooth sur form on)
    exact (largePrice hn hb hw big fp.le sp.le (off F G L geo.1 cubic smooth sur form cod away) long low).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  exact pay (show l ≤ m by unfold m; linarith) (double F G L geo.1 cod cubic smooth sur form van sf cube)

end DimensionGrowth.SharpKernel
