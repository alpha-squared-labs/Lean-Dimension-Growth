/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarShortFreeZeroBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSixCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimensionInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagIntegralModel
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels

/-! The projective estimate for every geometrically integral cubic of
singular codimension at least five. The low-coefficient model is balanced
after choosing bounded coordinates, and induction preserves the singular
codimension of the essential quotient. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The entire low-coefficient and short-free branch in the original
projective coordinates, with a uniform radius chosen before the cubic. -/
theorem polarFive_shortFreeProjective (good : Claim.goodReduction) (gauss : Claim.quadraticAndScalarSums)
    (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 10≤n) :
    ∃ R ≥ (1:ℝ), withEpsilon K n (fun F B ↦ (∃ c≥5,singularCodim F c) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (R*B)) := by
  obtain ⟨s,rfl⟩ : ∃ s,n=6+(s+1) := ⟨n-7,by omega⟩
  let n := 6+(s+1)
  obtain ⟨m,mo,frame⟩ := sixPolar_boxCoordinates K s
  obtain ⟨a,ao,normalize⟩ := cubicFrame_balanceCoefficients K
  let A := a*m
  have wide : 1≤A := one_le_mul_of_one_le_of_one_le ao mo
  obtain ⟨k,kp,B₀,count⟩ := polarShortFree_zeroBox good gauss slice weil budget K s large A wide
  let R := m*(A*m)
  have mp := zero_lt_one.trans_le mo
  refine ⟨R,one_le_mul_of_one_le_of_one_le mo (one_le_mul_of_one_le_of_one_le wide mo),?_⟩
  intro η hp
  let p := (n:ℝ)-2
  let S := atHeight (Set.univ : Set (Point K n)) B₀
  let C := max (k*m^p) (S.ncard:ℝ)
  refine ⟨C,(mul_pos kp (Real.rpow_pos_of_pos mp _)).trans_le (le_max_left ..),?_⟩
  rintro F geo B two ⟨cod,low,free⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have width : B≤m*B := le_mul_of_one_le_left bp.le mo
  by_cases active : B₀≤m*B
  · obtain ⟨G,geom,height,smooth,avoid,transfer⟩ := frame F geo cod
    obtain ⟨u,balanced⟩ := normalize n G
    let P := (u:K) • G
    have hpG : geoForm 3 P := geoForm_scale geom u.ne_zero
    obtain ⟨Q,model,hom,_⟩ := integralFormModel P hpG.1
      (one_le_mul_of_one_le_of_one_le ao (Height.one_le_mulHeight _)) balanced
    have coeffCap : a*coeffHeight G≤A*(m*B)^(19/25:ℝ) := calc
      _ ≤ a*(m*coeffHeight F) := mul_le_mul_of_nonneg_left height (zero_le_one.trans ao)
      _ ≤ A*(m*B)^(19/25:ℝ) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (low.trans (Real.rpow_le_rpow bp.le width (by norm_num))) (zero_le_one.trans wide)
    have size : largeCoefficients P (A*(m*B)^(19/25:ℝ)) := fun v hv ↦ ⟨(balanced v hv).1,
      fun place ↦ ((balanced v hv).2 place).trans coeffCap⟩
    have radius : shortFree G (A*(m*B)) := avoid _ (one_le_mul_of_one_le_of_one_le wide (one.trans width))
      (by simpa only [R,mul_assoc] using free)
    have sameVertex : vertex P=vertex G := by
      ext x
      change polar ((u:K) • G) x=0 ↔ polar G x=0
      rw [polar_scale]
      simp [u.ne_zero]
    have clean : singularCone (geometric (freezeTrailing (0:Vec K (s+1)) P))⊆{0} := by
      simpa [P,smul_eq_C_mul,geometric,singularCone,freezeTrailing,u.ne_zero] using smooth
    have no : shortFree P (A*(m*B)) := by simpa only [shortFree,sameVertex] using radius
    have result := count (m*B) active Q hom (model ▸ size) (model ▸ no) (model ▸ clean)
    have same : zeroBox (map (algebraMap (𝓞 K) K) Q) (m*B)=zeroBox G (m*B) := by
      rw [model]
      ext z
      simp [zeroBox,P,smul_eq_C_mul,u.ne_zero]
    rw [same] at result
    refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (transfer B one)).trans (result.2.trans ?_)⟩
    change k*(m*B)^p≤C*B^(p+η)
    rw [Real.mul_rpow mp.le bp.le,←mul_assoc]
    exact mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le one (by linarith))
      (Real.rpow_nonneg bp.le _) ((mul_pos kp (Real.rpow_pos_of_pos mp _)).le.trans (le_max_left ..))
  · have sub : atHeight (hypersurface F) B⊆S := fun x hx ↦ ⟨Set.mem_univ x,hx.2.trans (width.trans (le_of_not_ge active))⟩
    have pp : 0≤p+η := by dsimp only [p];linarith [show (10:ℝ)≤n by exact_mod_cast large]
    exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr (Set.ncard_le_ncard sub (atHeight_finite _ _))).trans
      ((le_max_right ..).trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans (le_max_right ..)) (Real.one_le_rpow one pp)))⟩

private theorem polarEffective_presentation {K : Type} [Field K] [CharZero K] {n s : ℕ}
    (F : Poly K n) (geo : geoForm 3 F) :
    (effective F=s ∧ ∃ c≥5,singularCodim F c) ↔ ∃ G : Poly K s,
      (effective G=s ∧ ∃ c≥5,singularCodim G c) ∧ presents F (fun x ↦ eval x G) := by
  constructor
  · rintro ⟨rank,c,hc,cod⟩
    obtain ⟨G,⟨r,g⟩,model⟩ := (effective_singularCodim_presentation F geo c).mp ⟨rank,cod⟩
    exact ⟨G,⟨r,c,hc,g⟩,model⟩
  · rintro ⟨G,⟨r,c,hc,g⟩,model⟩
    have h := (effective_singularCodim_presentation F geo c).mpr ⟨G,⟨r,g⟩,model⟩
    exact ⟨h.1,c,hc,h.2⟩

/-- Direct inference `Claim.codimensionAtLeastFive` over every fixed number field. The rank of an
essential model in this family is at least six, as its singular
codimension remains at least five after quotienting the vertex. -/
theorem codimensionAtLeastFive_of_polarAverages (low : Claim.lowDimensionalCubics)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction) (good : Claim.goodReduction)
    (gauss : Claim.quadraticAndScalarSums) (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) : Claim.codimensionAtLeastFive := by
  intro K _ _ n
  let C (m : ℕ) (F : Poly K m) := ∃ c≥5,singularCodim F c
  have fixed (s : ℕ) (fits : s≤n) : withEpsilon K n (fun F _ ↦ effective F=s ∧ C n F) := by
    by_cases hs : 3≤s
    swap
    · intro η pos
      refine ⟨1,one_pos,?_⟩
      rintro F geo B _ member
      obtain ⟨_,⟨_,c,hc,d,_,eq⟩,_⟩ := (polarEffective_presentation F geo).mp member
      omega
    let P (G : Poly K s) := effective G=s ∧ C s G
    let family (m : ℕ) (F : Poly K m) := ∃ G : Poly K s,P G ∧ presents F (fun x ↦ eval x G)
    have step (m : ℕ) (hm : s≤m) : ∃ M>(0:ℝ), withEpsilon K m (fun F B ↦ family m F ∧ shortFree F (M*B)) := by
      by_cases large : 10≤m
      · obtain ⟨M,mo,small⟩ := polarFive_shortFreeProjective good gauss slice weil budget K m large
        refine ⟨M,zero_lt_one.trans_le mo,((strong K m).union small).monoFamily ?_⟩
        rintro F B geo ⟨member,free⟩
        by_cases high : B^(19/25:ℝ)≤coeffHeight F
        · exact Or.inl ⟨by omega,high⟩
        · exact Or.inr ⟨((polarEffective_presentation F geo).mpr member).2,le_of_not_ge high,free⟩
      obtain ⟨d,rfl⟩ : ∃ d,m=d+2 := ⟨m-2,by omega⟩
      have small : withEpsilon K (d+2) (fun _ _ ↦ True) := fun η pos ↦
        cubicEstimate_of_variety ((low K (d+1) η pos).monoFamily (fun _ eq ↦ eq ▸ ⟨by omega,by omega⟩))
      exact ⟨1,one_pos,small.monoFamily (fun _ _ _ _ ↦ trivial)⟩
    have base : withEpsilon K s (fun F _ ↦ family s F) := by
      obtain ⟨M,_,estimate⟩ := step s le_rfl
      exact estimate.monoFamily (fun F B geo member ↦
        ⟨member,fullRank_shortFree ((polarEffective_presentation F geo).mpr member).1 (M*B)⟩)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le fits
    have result := ind K s 0 P hs (by simpa only [Nat.add_zero] using base)
      (fun a _ ↦ step _ (by omega)) v (Nat.zero_le _)
    exact result.monoFamily (fun F _ geo member ↦ (polarEffective_presentation F geo).mp member)
  intro η pos
  choose c cp estimates using fun i : Fin (n+1) ↦ fixed i (Nat.le_of_lt_succ i.isLt) η pos
  let T := 1+∑ i,c i
  have nonneg := Finset.sum_nonneg (s:=Finset.univ) (fun i _ ↦ (cp i).le)
  refine ⟨T,lt_add_of_pos_of_le one_pos nonneg,?_⟩
  intro F geo B two cod
  let i : Fin (n+1) := ⟨effective F,Nat.lt_succ_of_le (effective_le_variables F)⟩
  have own := estimates i F geo B two ⟨rfl,cod⟩
  exact own.weaken (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ ↦ (cp j).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)) (Real.rpow_nonneg (by linarith) _))

end DimensionGrowth
