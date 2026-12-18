/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.TruncatedCone
public import DimensionGrowth.Sharp.LinearDivisors
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularConeGenerators
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

public import DimensionGrowth.Sharp.QuarticSelection

/-! Points which do not need a sum of integral quartic sections. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpPlane SharpQuartic SharpCaps

private theorem polarProjectiveCut (K : Type) [Field K] [NumberField K] (m k : ℕ) (_hm : 2 ≤ m) :
    ∃ C > (0:ℝ), ∀ F : Poly K (m+2), geoForm (k+2) F → ∀ B ≥ (1:ℝ),
      CardBound {p ∈ atHeight (hypersurface F) B | gradientAt F p.rep = 0} (C*B^m) := by
  obtain ⟨A,ha,proj⟩ := geometricCover_height_bound K (m+2) ((k+1)*(k+2))
  refine ⟨A,ha,?_⟩
  intro F geo B hb
  obtain ⟨j,nz⟩ : ∃ i, pderiv i F ≠ 0 := by
    by_contra! none
    have e : C (↑(k+2:ℕ):K)*F=0 := by
      simpa only [none,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] using geo.1.sum_X_mul_pderiv.symm
    exact (mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast (show k+2≠0 by omega))) geo.irreducible.ne_zero) e
  have hom : (pderiv j F).IsHomogeneous (k+1) := geo.1.pderiv
  let G := pderiv j F
  have hg : G.IsHomogeneous (k+1) := hom
  let I := Ideal.span {F}
  have proper : G ∉ I := by
    intro h
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) nz
    rw [geo.1.totalDegree geo.irreducible.ne_zero,hg.totalDegree nz] at le
    omega
  obtain ⟨l,total,good,covers⟩ := properSection_components I
    (projectiveIdeal_of_irreducibleForm geo.1 geo.irreducible (by omega))
    (hypersurface_dimDegree geo.1 geo.irreducible.ne_zero (by omega)) hg proper (by omega)
  let S := hypersurface F ∩ hypersurface G
  have supply (R : ℝ) (hr : 1 ≤ R) : CardBound (atHeight S R) (A*R^m) := by
    refine proj K S m (by omega) l total ?_ ?_ R hr
    · intro t ht
      obtain ⟨_,prime,dim,pos,deg⟩ := good t ht
      exact ⟨prime,deg,pos,dim.le⟩
    · rintro p ⟨onF,onG⟩
      have eq : extendVec (algebraMap K K) p.rep = p.rep := by ext; simp [extendVec]
      rw [eq]
      refine (covers p.rep p.rep_ne_zero).mp ((mem_zeroLocus_principalSection I G p.rep).mpr ⟨?_,onG⟩)
      rw [show I = Ideal.span {F} from rfl,zeroLocus_span]
      simpa only [Set.mem_ofPred_eq,Set.forall_mem_singleton,MvPolynomial.aeval_eq_eval] using (show eval p.rep F = 0 from onF)
  refine (supply B hb).subset ?_
  rintro p ⟨hp,zero⟩
  exact ⟨⟨hp.1,congrFun zero j⟩,hp.2⟩

def Claim.quarticSectionReduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 3 ≤ m →
    ∃ A ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K (m+4), geoForm 4 F → (∀ v ∈ vertex F, v = 0) →
      ∀ B ≥ (2:ℝ), ∃ S ⊆ atHeight (hypersurface F) B,
      CardBound (atHeight (hypersurface F) B \ S) (C*B^(m+2)) ∧
      (∀ p ∈ S, ∀ U ∈ onLines F, p ∈ linearPoints U → B^(1-1/((m+3:ℕ):ℝ)) < planeHeight U) ∧
      ∀ p ∈ S, ∃ W : Submodule K (Vec K (m+4)), finrank K W = 4 ∧ p ∈ linearPoints W ∧
        ¬ SharpPencil.bad F 4 W ∧ planeHeight W ≤ A*B^(sectionPower ↑(m+3:ℕ))

set_option maxHeartbeats 650000 in
theorem Result.quarticSectionReduction : Claim.quarticSectionReduction := by
  intro K _ _ m hm
  obtain ⟨A,hA,select⟩ := quarticIntegralSection K m
  obtain ⟨a,ha,sing⟩ := polarProjectiveCut K (m+2) 2 (by omega)
  obtain ⟨b,hb,small⟩ := quarticShortNormal K (m+1) (by omega)
  obtain ⟨c,hc,lines⟩ := quarticShortLines K (m+1) (by omega) A hA
  refine ⟨A,hA,a+b+c,by positivity,?_⟩
  intro F geo nv B big
  have hB : 1 ≤ B := by linarith
  let r : ℝ := ((m+3:ℕ):ℝ)
  let D := B^(1-1/r)
  let S := {p ∈ atHeight (hypersurface F) B | gradientAt F p.rep ≠ 0 ∧
    B^(normalPower r) ≤ firstNormal p ∧ ∀ U ∈ onLines F, p ∈ linearPoints U → A*D < planeHeight U}
  refine ⟨S,fun p h ↦ h.1,?_,?_,?_⟩
  · have L := lines F geo nv B big
    rw [show ((m+1:ℕ):ℝ)+2 = r by unfold r; push_cast; ring] at L
    rw [add_mul,add_mul]
    apply (((sing F geo B hB).union (small F geo B big)).union L).subset
    rintro p ⟨hp,miss⟩
    by_cases sm : gradientAt F p.rep = 0
    · exact Or.inl (Or.inl ⟨hp,sm⟩)
    rcases le_total (firstNormal p) (B^(normalPower r)) with low|large
    · exact Or.inl (Or.inr ⟨hp,low⟩)
    right
    refine ⟨?_,hp.2⟩
    by_contra no
    exact miss ⟨hp,sm,large,fun U hU mem ↦ lt_of_not_ge (fun le ↦ no ⟨U,hU,le,mem⟩)⟩
  · intro p h U hU mem
    exact lt_of_le_of_lt (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hB) _) hA)
      (h.2.2.2 U hU mem)
  · rintro p ⟨hp,sm,large,away⟩
    rcases select F geo B hB p hp sm large with ⟨U,hU,low,mem⟩|good
    · exact ((away U hU mem).not_ge low).elim
    · exact good

end DimensionGrowth
