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

/-! For a nonvertex first column use its polar on the second column.
All vertex first columns are contained in one proper derivative cut. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem polarProperCut (K : Type) [Field K] [NumberField K] (m k : ℕ) (hm : 2 ≤ m) :
    ∃ C > (0:ℝ), ∀ F G : Poly K (m+2), geoForm (k+2) F → G.IsHomogeneous (k+1) → G ≠ 0 →
      ∀ B ≥ (1:ℝ), CardBound {x ∈ zeroBox F B | eval x G = 0} (C*B^m) := by
  obtain ⟨A,ha,proj⟩ := geometricCover_height_bound K (m+2) ((k+1)*(k+2))
  obtain ⟨D,hd,cone⟩ := truncatedConeBox K (m+2) m hm
  refine ⟨D*max 1 A,by positivity,?_⟩
  intro F G geo hg nz B hb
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
  let X := {x | eval x F = 0 ∧ eval x G = 0}
  have lift : ∀ x ∈ X, ∀ h : x ≠ 0, Projectivization.mk K x h ∈ S := by
    rintro x ⟨f,g⟩ h
    let p := Projectivization.mk K x h
    obtain ⟨a,eq⟩ := Projectivization.exists_smul_eq_mk_rep K x h
    change (a:K) • x = p.rep at eq
    change eval p.rep F = 0 ∧ eval p.rep G = 0
    rw [←eq,geo.1.eval_smul,hg.eval_smul,f,g,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩
  have full := cone (max 1 A) (le_max_left ..) S X lift B hb
    (fun R hr _ ↦ (supply R (by linarith)).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (by linarith) _)))
  exact full.subset (fun _ h ↦ ⟨⟨h.1.2,h.2⟩,h.1.1⟩)

theorem vertexPartial {K : Type} [Field K] [CharZero K] {n k : ℕ}
    {F : Poly K n} (geo : geoForm (k+2) F) :
    ∃ G : Poly K n, G.IsHomogeneous (k+1) ∧ G ≠ 0 ∧ ∀ v ∈ vertex F, eval v G = 0 := by
  obtain ⟨j,nz⟩ : ∃ i, pderiv i F ≠ 0 := by
    by_contra! none
    have e : C (↑(k+2:ℕ):K)*F=0 := by
      simpa only [none,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] using geo.1.sum_X_mul_pderiv.symm
    exact (mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast (show k+2≠0 by omega))) geo.irreducible.ne_zero) e
  have hom : (pderiv j F).IsHomogeneous (k+1) := geo.1.pderiv
  refine ⟨_,hom,nz,?_⟩
  intro v hv
  have eq := eval_add_vertex _ (vertex_pderiv F hv j) 0 1
  have zero := hom.eval_smul (0:K) v
  simpa using (show eval (0+ (1:K) • v) (pderiv j F) = 0 from eq.trans (by simpa using zero))

end DimensionGrowth
