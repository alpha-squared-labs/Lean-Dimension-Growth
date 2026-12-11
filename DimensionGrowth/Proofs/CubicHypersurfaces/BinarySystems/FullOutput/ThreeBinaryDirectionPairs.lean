/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryImageEquation
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryOutputMaps
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
public import DimensionGrowth.Statements.Sources

/-! Uniform height counts for the source and target directions of a basis
of binary quadrics over an arbitrary fixed number field. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

def binaryQuadricDirectionPairs {K : Type} [Field K] [NumberField K] (Q : Fin 3 → Poly K 2)
    (T J : ℝ) : Set (Point K 2 × Point K 3) :=
  {z | T≤z.1.mulHeight ∧ z.1.mulHeight≤2*T ∧ J≤z.2.mulHeight ∧ z.2.mulHeight≤2*J ∧
    ∃ a : K,a≠0 ∧ (fun i ↦ eval z.1.rep (Q i))=a • z.2.rep}

/-- Projective binary directions of relative height at most `2T`. -/
theorem binarySlope_sourcePointCount (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ),∀ T≥(1:ℝ),CardBound (atHeight (Set.univ : Set (Point K 2)) (2*T)) (C*T^2) := by
  obtain ⟨c,pc,count⟩ := linearSpacePoint_height_count K 2 1
  refine ⟨8*c,by positivity,?_⟩
  intro T unit
  let U : Submodule K (Vec K 2) := ⊤
  have full : linearPoints U=Set.univ := by ext; simp [linearPoints,U]
  have all := count U (by simp [U]) (2*T) (by linarith)
  rw [full] at all
  apply all.weaken
  have den : 1≤planeHeight U := Height.one_le_mulHeight _
  have side := div_le_self (by positivity : 0≤(2*T)^2) den
  have flo : (2*T)^1≤(2*T)^2 := pow_le_pow_right₀ (by linarith : 1≤2*T) (by decide)
  calc
    _ ≤ c*((2*T)^2+(2*T)^2) := mul_le_mul_of_nonneg_left (add_le_add flo side) (by linarith)
    _ = _ := by ring

private theorem conicTargets (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    {η : ℝ} (pos : 0<η) : ∃ C>(0:ℝ), ∀ P : Poly K 3,P.IsHomogeneous 2 → Irreducible P →
      ∀ J≥(1:ℝ),CardBound (atHeight (hypersurface P) (2*J)) (C*J^(1+η)) := by
  obtain ⟨c,κ,pc,curves,_⟩ := pub K 2 (by decide)
  obtain ⟨L,pL,logs⟩ := logPower_height_bound 12 pos
  refine ⟨4*c*L*2^(1+η),by positivity,?_⟩
  intro P hom irr J unit
  let B := 2*J
  have big : 2≤B := by dsimp [B]; linarith
  have bp : 0<B := by linarith
  have right := ((curves (Ideal.span {P}) 2 B (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) big).1 (by decide))
  rw [idealPoints_span_form] at right
  apply right.weaken
  norm_num at ⊢
  calc
    c*4*B*Real.log (3*B)^12 ≤ c*4*B*(L*B^η) := mul_le_mul_of_nonneg_left (logs B big) (by positivity)
    _ = 4*c*L*B^(1+η) := by rw [Real.rpow_add bp,Real.rpow_one]; ring
    _ = _ := by rw [show B=2*J from rfl,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0≤J)]; ring

/-- The actual height-pair count is O(K,η) min(T²,J^(1+η)), uniformly in
the three quadrics, their coefficients and the two height ranges. -/
theorem threeBinary_directionPairCount (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    {η : ℝ} (pos : 0<η) : ∃ C>(0:ℝ),∀ Q : Fin 3 → Poly K 2,
      (∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q → ∀ T J : ℝ, 1≤T → 1≤J →
      CardBound (binaryQuadricDirectionPairs Q T J) (C*min (T^2) (J^(1+η))) := by
  classical
  obtain ⟨a,pa,sources⟩ := binarySlope_sourcePointCount K
  obtain ⟨b,pb,targets⟩ := conicTargets pub K pos
  refine ⟨max a b,pa.trans_le (le_max_left ..),?_⟩
  intro Q quad indep T J hT hJ
  let Z := binaryQuadricDirectionPairs Q T J
  let H (x : Vec K 2) (i : Fin 3) := eval x (Q i)
  obtain ⟨_,_,project⟩ := binaryQuadricBasis_projective Q quad indep
  have injFirst : Set.InjOn Prod.fst Z := by
    rintro ⟨x,p⟩ hx ⟨y,q⟩ hy eq
    change x=y at eq
    subst y
    obtain ⟨c,nc,cp⟩ := hx.2.2.2.2
    obtain ⟨d,nd,dq⟩ := hy.2.2.2.2
    have prop : (d/c) • q.rep=p.rep := by
      have tmp := congrArg (fun v : Vec K 3 ↦ c⁻¹ • v) (dq.symm.trans cp)
      simpa only [smul_smul,inv_mul_cancel₀ nc,one_smul,div_eq_inv_mul] using tmp
    have same := p.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨d/c,prop⟩).trans q.mk_rep)
    exact Prod.ext rfl same
  have injSecond : Set.InjOn Prod.snd Z := by
    rintro ⟨x,p⟩ hx ⟨y,q⟩ hy eq
    change p=q at eq
    subst q
    obtain ⟨c,nc,cp⟩ := hx.2.2.2.2
    obtain ⟨d,nd,dp⟩ := hy.2.2.2.2
    have normal : H x.rep ∈ K ∙ H y.rep := Submodule.mem_span_singleton.mpr ⟨c/d,by
      change (c/d) • (fun i ↦ eval y.rep (Q i))=fun i ↦ eval x.rep (Q i)
      rw [dp,cp,smul_smul,div_mul_cancel₀ _ nd]⟩
    obtain ⟨s,same⟩ := Submodule.mem_span_singleton.mp (project x.rep y.rep normal)
    exact Prod.ext (x.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨s,same⟩).trans y.mk_rep)) rfl
  by_cases left : T^2≤J^(1+η)
  · rw [min_eq_left left]
    have bound := sources T hT
    have maps : Set.MapsTo Prod.fst Z (atHeight (Set.univ : Set (Point K 2)) (2*T)) :=
      fun _ hz ↦ ⟨Set.mem_univ _,hz.2.1⟩
    exact ⟨Set.Finite.of_injOn maps injFirst bound.1,(Nat.cast_le.mpr
      (Set.ncard_le_ncard_of_injOn _ maps injFirst bound.1)).trans (bound.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)))⟩
  · rw [min_eq_right (le_of_not_ge left)]
    obtain ⟨P,hom,irr,_,van⟩ := threeBinary_outputConic Q quad indep
    have bound := targets P hom irr J hJ
    have maps : Set.MapsTo Prod.snd Z (atHeight (hypersurface P) (2*J)) := by
      rintro ⟨x,p⟩ hz
      obtain ⟨c,nc,cp⟩ := hz.2.2.2.2
      have zero := van x.rep
      rw [cp,hom.eval_smul] at zero
      exact ⟨(mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ nc),hz.2.2.2.1⟩
    exact ⟨Set.Finite.of_injOn maps injSecond bound.1,(Nat.cast_le.mpr
      (Set.ncard_le_ncard_of_injOn _ maps injSecond bound.1)).trans (bound.2.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))⟩

end DimensionGrowth
