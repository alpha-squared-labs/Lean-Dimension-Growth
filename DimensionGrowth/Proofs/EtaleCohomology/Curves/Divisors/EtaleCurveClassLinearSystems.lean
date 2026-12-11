/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveReducedClassParameters
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveTorsionSections

/-! Testing linear equivalence and rigidity through bounded effective divisors
on the affine curve obtained by removing the base point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
open DivisorMoving
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)
  (o : closedPoints C)
local notation "p" => ordinaryClosedPrincipalDivisor C dim
local notation "W" => WeilDivisor (closedPoints C)
local notation "O" => WeilDivisor.ofPoint o
local notation "q" => divisorParameterClass (p) o

include f in
/-- Two equivalent divisors on the punctured curve differ on the full curve by a
principal divisor and the degree difference times the base point. -/
theorem parameterClass_eq_iff_principal (A B : W) :
    (q) A = (q) B ↔ ∃ a, A - B = (p) a + (WeilDivisor.degree A - WeilDivisor.degree B) • O := by
  let r := restrictAway o
  let Q := QuotientAddGroup.mk' (r.comp (p)).range
  have rel : Q (r (A-B)) = (q) A - (q) B := by rw [map_sub,map_sub]; rfl
  rw [← sub_eq_zero,← rel]
  refine (QuotientAddGroup.eq_zero_iff _).trans ?_
  constructor
  · rintro ⟨a,ha⟩
    let T := A-B-(p) a
    have supported := eq_point_of_restrictAway_eq_zero o T
      ((map_sub r _ _).trans (sub_eq_zero.mpr ha.symm))
    have count := congrArg WeilDivisor.degree supported
    have principal := properCurve_principalDivisor_degree f dim (fun x ↦ smoothCartier_closedPointDVR f x.val x.property)
    have degree : WeilDivisor.degree A - WeilDivisor.degree B = T.coeff o := by
      simpa only [T,map_sub,principal,sub_zero,map_zsmul,WeilDivisor.degree_ofPoint,zsmul_one,Int.cast_id] using count
    exact ⟨a,by rw [degree,← supported]; dsimp [T]; abel⟩
  · rintro ⟨a,ha⟩
    have ro : r O = 0 := WeilDivisor.pullback_ofPoint_of_notMem_range _ fun ⟨x,h⟩ ↦ x.property h
    exact ⟨a,by change r ((p) a) = r (A-B); rw [ha,map_add,map_zsmul,ro,smul_zero,add_zero]⟩

include f in
/-- One uniformly bounded effective complement, disjoint from the base point, tests
equality of two punctured classes by two principal-divisor tests. -/
theorem parameterClass_eq_iff_bounded_complement :
    ∃ m : ℕ, ∀ A B : W, (q) A = (q) B ↔ ∃ Z : W,
      0 ≤ Z ∧ WeilDivisor.degree Z ≤ m ∧ Z.coeff o = 0 ∧ (q) (A+Z) = 0 ∧ (q) (B+Z) = 0 := by
  obtain ⟨m,param⟩ := geometricCurve_bijective_reducedParameters f dim
  refine ⟨m,fun A B ↦ ⟨?_,?_⟩⟩
  · intro eq
    obtain ⟨Z,hZ,hc⟩ := (param o).surjOn (Set.mem_univ (-(q) A))
    exact ⟨Z,hZ.1,hZ.2.1,hZ.2.2.1,by rw [map_add,hc,add_neg_cancel],
      by rw [map_add,← eq,hc,add_neg_cancel]⟩
  · rintro ⟨Z,_,_,_,hA,hB⟩
    exact add_right_cancel (by simpa only [map_add] using hA.trans hB.symm)

include f in
/-- Rigidity of an affine effective divisor can be tested among affine effective
representatives of degree at most its own degree. -/
theorem parameterClass_rigid_iff (A : W) (away : A.coeff o = 0) :
    (∀ a, 0 ≤ A + (p) a → (p) a = 0) ↔
      ∀ B : W, 0 ≤ B → B.coeff o = 0 → WeilDivisor.degree B ≤ WeilDivisor.degree A →
        (q) A = (q) B → A = B := by
  have principal := properCurve_principalDivisor_degree f dim (fun x ↦ smoothCartier_closedPointDVR f x.val x.property)
  constructor
  · intro rigid B hB Bo small eq
    obtain ⟨a,ha⟩ := (parameterClass_eq_iff_principal f dim o A B).mp eq
    let t := WeilDivisor.degree A - WeilDivisor.degree B
    have back : t • O = A - B - (p) a := by rw [ha]; abel
    have h : A + (p) (-a) = B + t • O := by rw [map_neg,back]; abel
    have zero := rigid (-a) (h ▸ add_nonneg hB (zsmul_nonneg (WeilDivisor.ofPoint_nonneg o) (sub_nonneg.mpr small)))
    rw [zero,add_zero] at h
    have co := congrArg (fun D : W ↦ D.coeff o) h
    have tz : t = 0 := by simpa [away,Bo] using co.symm
    simpa only [tz,zero_smul,add_zero] using h
  · intro unique a nonneg
    let E := A + (p) a
    let t := E.coeff o
    let B := E - t • O
    have tpos : 0 ≤ t := WeilDivisor.coeff_nonneg nonneg o
    have Bo : B.coeff o = 0 := by simp [B,t]
    have hB : 0 ≤ B := (WeilDivisor.nonneg_iff _).mpr fun x ↦ by
      by_cases h : x = o
      · exact h ▸ Bo.ge
      · simpa [B,E,WeilDivisor.coeff_ofPoint_of_ne h] using WeilDivisor.coeff_nonneg nonneg x
    have deg : WeilDivisor.degree B = WeilDivisor.degree A - t := by simp [B,E,principal]
    have eq : (q) A = (q) B := (parameterClass_eq_iff_principal f dim o A B).mpr ⟨-a,by
      rw [map_neg,deg,show WeilDivisor.degree A - (WeilDivisor.degree A - t) = t by abel]
      dsimp [B,E]; abel⟩
    have same := unique B hB Bo (deg ▸ sub_le_self _ tpos) eq
    have dz := congrArg WeilDivisor.degree same
    rw [deg] at dz
    have tz : t = 0 := by omega
    change A = A + (p) a - t • O at same
    rw [tz,zero_smul,sub_zero] at same
    exact add_left_cancel ((add_zero A).trans same).symm

variable [Algebra k C.functionField] (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)

include f scalars in
/-- For a degree-n effective divisor away from o, its punctured class vanishes exactly
when a nonzero section of L(n[o]) reaches the specified orders at its affine points. -/
theorem parameterClass_zero_iff_section (A : W) (n : ℕ) (deg : WeilDivisor.degree A = n)
    (eff : 0 ≤ A) (away : A.coeff o = 0) :
    (q) A = 0 ↔ ∃ u : C.functionField, u ≠ 0 ∧ u ∈ ordinaryDivisorSections (k := k) (n • O) ∧
      ∀ x : closedPoints C, x ≠ o → A.coeff x ≤ C.ord u x.val := by
  let reg (x : closedPoints C) := smoothCartier_closedPointDVR f x.val x.property
  have test := mem_ordinaryDivisorSections_iff f scalars reg (n • O)
  have cls := parameterClass_eq_iff_principal f dim o A 0
  simp only [map_zero,sub_zero,deg,natCast_zsmul] at cls
  constructor
  · intro zero
    obtain ⟨a,ha⟩ := cls.mp zero
    refine ⟨a.toMul.val,a.toMul.ne_zero,(test _).mpr fun _ x ↦ ?_,fun x hx ↦ ?_⟩
    · have h := WeilDivisor.coeff_nonneg eff x
      rw [ha,WeilDivisor.coeff_add,ordinaryClosedPrincipalDivisor_coeff] at h
      omega
    · rw [ha,WeilDivisor.coeff_add,ordinaryClosedPrincipalDivisor_coeff,WeilDivisor.coeff_nsmul,
        WeilDivisor.coeff_ofPoint_of_ne hx,mul_zero,add_zero]
  · rintro ⟨u,nu,sectionMem,marked⟩
    let a := Additive.ofMul (Units.mk0 u nu)
    let E := (p) a + n • O
    have h : 0 ≤ E-A := (WeilDivisor.nonneg_iff _).mpr fun x ↦ by
      rw [WeilDivisor.coeff_sub,sub_nonneg]
      change A.coeff x ≤ ((p) a + n • O).coeff x
      rw [WeilDivisor.coeff_add,ordinaryClosedPrincipalDivisor_coeff]
      change A.coeff x ≤ C.ord u x.val + _
      by_cases xo : x = o
      · subst x
        rw [away]
        have b := (test u).mp sectionMem nu o
        omega
      · rw [WeilDivisor.coeff_nsmul,WeilDivisor.coeff_ofPoint_of_ne xo,mul_zero,add_zero]
        exact marked x xo
    have eq := WeilDivisor.eq_zero_of_degree_eq_zero h (by simp [E,properCurve_principalDivisor_degree f dim reg,deg])
    exact cls.mpr ⟨a,(sub_eq_zero.mp eq).symm⟩

end DimensionGrowth.EtaleCompactSections
