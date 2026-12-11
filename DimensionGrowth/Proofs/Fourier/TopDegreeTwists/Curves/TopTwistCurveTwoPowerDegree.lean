/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveCoverDegree
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricTateSheaf
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Compact Kummer degree on smooth proper geometric curves at every
two-power modulus, with the same statement after a finite puncture. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {C : Scheme.{0}} [IsIntegral C]
  (f : C ⟶ Spec (.of K)) [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C=1)
/-- The kernel of the actual étale Picard degree is divisible by every
power of two. The halves are again in the degree-zero subgroup. -/
theorem geometricCurve_picardDegreeZero_twoPower [IsNoetherian C] (n : ℕ) (z : Sheaf.H.{0} (etaleUnits C) 1)
    (hz : smoothProperEtalePicardDegree f dim z=0) : ∃ w, (2^n:ℕ) • w=z := by
  let deg := smoothProperEtalePicardDegree f dim
  have half (x : Sheaf.H.{0} (etaleUnits C) 1) (hx : deg x=0) : ∃ y, (2:ℕ) • y=x := by
    let e := smoothCurveWeilClassEtalePicard f dim
    let q := QuotientAddGroup.mk' (ordinaryClosedPrincipalDivisor C dim).range
    obtain ⟨u,hu⟩ := QuotientAddGroup.mk'_surjective _ (e.symm x)
    have ux : e (q u)=x := (congrArg e hu).trans (e.apply_symm_apply x)
    let d := (smoothCurveCartierWeilEquiv f dim).symm u
    have du : smoothCurveCartierWeilEquiv f dim d=u := AddEquiv.apply_symm_apply _ _
    have cls : Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d=x := by
      rw [←smoothCurveWeilClassEtalePicard_divisor f dim,du]
      exact ux
    have degU : WeilDivisor.degree u=0 := by
      rw [←du,←smoothProperEtalePicardDegree_class f dim,cls]
      exact hx
    obtain ⟨v,a,div⟩ := geometricCurve_ordinaryDegreeZeroDivision f dim u degU
    have pr : q (ordinaryClosedPrincipalDivisor C dim a)=0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
    refine ⟨e (q v),?_⟩
    rw [←ux,div,map_add,map_nsmul,pr,add_zero,map_nsmul]
  induction n generalizing z with
  | zero => exact ⟨z,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := half z hz
    have dy : deg y=0 := by
      have eq : (2:ℕ) • deg y=0 := (deg.map_nsmul 2 y).symm.trans ((congrArg deg hy).trans hz)
      rw [two_nsmul] at eq
      omega
    obtain ⟨w,hw⟩ := ih y dy
    exact ⟨w,by rw [pow_succ',mul_smul,hw,hy]⟩

/-- Kummer and the integral Picard degree compute the actual top group
at every binary precision. -/
def geometricCurve_twoPowerKummerDegree (n : ℕ) :
    Sheaf.H.{0} (etaleRoots C (2^n)) 2 ≃+ ZMod (2^n) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian C := {}
  let m := 2^n
  have pos : 0<m := pow_pos (by decide : 0<2) _
  have unit : IsUnit (m : Γ(C,⊤)) := by
    change IsUnit (((2:ℕ)^n:ℕ) : Γ(C,⊤))
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (twoUnit_of_base f).pow n
  let e := smallKummer_topEquiv C m pos unit (fun b _ ↦ (geometricCurve_units_H2 f dim).elim b 0)
  let deg := smoothProperEtalePicardDegree f dim
  let hu := (smoothProperEtalePicardDegree_surjective f dim 1).choose_spec
  exact e.symm.trans (degreeReduction m deg hu (geometricCurve_picardDegreeZero_twoPower f dim n))

variable {U : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x∉Set.range j}]

/-- After choosing a primitive geometric root, constant coefficients mod
2ⁿ have cyclic compact cohomology of order 2ⁿ in degree two. -/
def geometricCurve_compactTwoPowerDegree (n : ℕ) :
    let R := ZMod (2^n)
    compactCohomology j ((constantSheaf U.smallEtaleTopology (ModuleCat R)).obj (ModuleCat.of R R)) 2 ≃+ R := by
  let m := 2^n
  let R := ZMod m
  have pos : 0<m := pow_pos (by decide : 0<2) _
  have : NeZero m := ⟨pos.ne'⟩
  have unit : (m : K)≠0 := by simpa only [m,Nat.cast_pow,Nat.cast_ofNat] using pow_ne_zero n (NeZero.ne (2:K))
  have : NeZero (m : K) := ⟨unit⟩
  let G := Additive (rootsOfUnity m K)
  have card : Nat.card G=m := HasEnoughRootsOfUnity.natCard_rootsOfUnity K m
  let coeff : R ≃+ G := (ZMod.ringEquivCongr card.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv (G:=G) inferInstance)
  let M := ModuleCat.of R R
  let a := AddEquiv.ofBijective (Sheaf.H.map (compactConstantInclusion j M) 2) (compactConstantCohomology_finiteBoundary j f M 0)
  let ec : AddCommGrpCat.of R ≅ AddCommGrpCat.of G := coeff.toAddCommGrpIso
  let q := (constantSheaf C.smallEtaleTopology AddCommGrpCat.{0}).mapIso ec ≪≫ EndpointOrthogonality.geometricRootsConstantIso f m pos unit
  exact a.trans (((Sheaf.functorH.{0} C.smallEtaleTopology 2).mapIso q).addCommGroupIsoToAddEquiv.trans (geometricCurve_twoPowerKummerDegree f dim n))

end DimensionGrowth.EtaleCompactSections
