/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLinePencilTrace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilSplitImages
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolarCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitMemberCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryPolarImages
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryPolarImages
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FiveSingleLineBinaryPolarImages. -/
public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel

theorem binaryImage (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0<n)
    (D η : ℝ) (one : 1≤D) (pos : 0<η) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (T A : Submodule K (Vec K n)) (a b h : Vec K n) (B : ℝ),
      geoForm 3 F → singularCodim F 3 → 2≤B → coeffHeight F≤D*B^D →
      (dotProductEquiv K _ a).ker⊓(dotProductEquiv K _ b).ker=T → finrank K T+2=n →
      Height.mulHeight a≤D*B^D → Height.mulHeight b≤D*B^D →
      A≤pencilTangentRadical F T → h∈A → h∉vertex F →
      ∀ r : ℝ, 1 ≤ r → r ≤ B → h∈integralBox K n r →
      let U := integralBoxSpan A r
      CardBound (U.mkQ '' {x∈zeroBox F B | eval x (polar F h)=0})
        (C*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  classical
  obtain ⟨d,hd,spanHeight⟩ := integralBoxSpan_height_le_pow latticeMinima K n
  obtain ⟨q,hq,polarHeight⟩ := polarHyperplane_height K n hn
  let R := (2:ℝ)^finrank ℚ K
  let M := max (max (D+1) (n:ℝ)) (max (d*R^n) (q*D*R))
  have dM : D+1≤M := (le_max_left ..).trans (le_max_left ..)
  have nM : (n:ℝ)≤M := (le_max_right ..).trans (le_max_left ..)
  have uM : d*R^n≤M := (le_max_left ..).trans (le_max_right ..)
  have qM : q*D*R≤M := (le_max_right ..).trans (le_max_right ..)
  have mOne : 1≤M := by linarith
  obtain ⟨c,hc,flag⟩ := binaryRadical_flagImage K n hn M η mOne pos
  obtain ⟨l,hl,linear⟩ := smallRadical_linearTraceImage latticeMinima K n η pos
  refine ⟨l+2*c,by positivity,?_⟩
  intro F T A a b h B geo cod big fh joint td ah bh radical hh nv r hr le short U
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  have scale : r ≤ R*B := le.trans (le_mul_of_one_le_left bp.le ro)
  have promote {k z : ℝ} (le : k≤M) (le' : z≤M) : k*B^z≤M*B^M :=
    mul_le_mul le (Real.rpow_le_rpow_of_exponent_le bo le') (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
  have price : D*B^D≤M*B^M := promote (by linarith) (by linarith)
  have hu : planeHeight U≤M*B^M := calc
    _ ≤ d*r^n := spanHeight A _ hr
    _ ≤ d*(R*B)^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hr) scale _) (zero_le_one.trans hd)
    _ = (d*R^n)*B^(n:ℝ) := by rw [mul_pow,Real.rpow_natCast,mul_assoc]
    _ ≤ _ := promote uM nM
  have ker (t : Vec K n) (ht : t∈T) : quadricHessian K n (polar F h)*ᵥt=0 := by
    rw [show quadricHessian K n (polar F h)=hessian F h from cubicHessianMap_apply geo.1 h,
      cubicHessian_mul_swap geo.1 h t]
    exact ((mem_pencilTangentRadical ..).mp (radical hh)).2 t ht
  obtain ⟨W,num,member,cover⟩ := binaryRadical_cover (cubicPolar_homogeneous geo.1 h) nv T td ker
  let X := {x∈zeroBox F B | eval x (polar F h)=0}
  let N := c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)
  have openPart : CardBound (U.mkQ '' {x∈X | x∉T}) (2*N) := by
    apply cardBound_of_set_cover num _ (fun w ↦ U.mkQ '' ((w.val : Set _)∩zeroBox F B))
    · rintro _ ⟨x,⟨⟨box,zero⟩,out⟩,rfl⟩
      obtain ⟨w,hw,hit⟩ := cover x zero out
      exact ⟨⟨w,hw⟩,x,⟨hit,box⟩,rfl⟩
    · exact mul_nonneg (mul_nonneg hc.le (Height.mulHeight_pos _).le) (Real.rpow_nonneg bp.le _)
    · intro w
      obtain ⟨wd,tw,van⟩ := member w w.property
      obtain ⟨e,ne,he,meet⟩ := binaryRadical_transverseNormal a b _ ah bh T w.val td wd tw joint
      have wh : planeHeight w.val≤M*B^M := calc
        _ ≤ q*coeffHeight F*(R*B) := polarHeight F w h _ geo.1 wd van nv (one_le_mul_of_one_le_of_one_le ro bo) ⟨short.1,fun i v ↦ (short.2 i v).trans scale⟩
        _ ≤ q*(D*B^D)*(R*B) := by gcongr
        _ = (q*D*R)*B^(D+1) := by rw [Real.rpow_add_one bp.ne'];ring
        _ ≤ _ := promote qM dM
      exact flag F T A U w e B geo cod big ne td wd meet radical (integralBoxSpan_le ..) (fh.trans price) (he.trans price) wh hu
  have ut : U≤T := fun x hx ↦ ((mem_pencilTangentRadical ..).mp (radical ((integralBoxSpan_le A r) hx))).1
  have all := ((linear U T B ut td.le big).union openPart).subset (S:=U.mkQ '' X) (by
    rintro _ ⟨x,hx,rfl⟩
    by_cases hit : x∈T
    · exact Or.inl ⟨x,⟨hit,hx.1.1⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,hit⟩,rfl⟩)
  exact all.weaken (le_of_eq (by dsimp only [N];ring))

end DimensionGrowth.SharpKernel
