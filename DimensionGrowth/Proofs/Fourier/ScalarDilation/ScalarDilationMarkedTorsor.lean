/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationAdditiveModel
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedTorsorLayers

/-! The marked model used to integrate a nonzero scalar multiple of the
linear Artin–Schreier phase. The scalar can vary over the parameter scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S] [IsDomain S]

private def lineScale (u : Sˣ) : S[X] ≃ₐ[S] S[X] := by
  letI : Invertible (u:S) := u.invertible
  exact algEquivCMulXAddC (u:S) 0

omit [IsDomain S] in
private theorem lineScale_apply (u : Sˣ) (f : S[X]) :
    lineScale u f = f.comp (C (u:S)*Polynomial.X) := by
  simp [lineScale,algEquivCMulXAddC_apply,aeval_def,comp]

/-- Rescale the roots, including those omitted in a nonreduced boundary
equation, without introducing a ramified section over the parameter. -/
theorem exists_monic_separable_scaledMark (u : Sˣ) (q : S[X]) (mon : q.Monic) (sep : q.Separable) :
    ∃ h : S[X], h.Monic ∧ h.Separable ∧ h.comp (C (u:S)*Polynomial.X) = C ((u:S)^q.natDegree)*q := by
  let v := (u⁻¹:Sˣ)
  let t := C (v:S)*Polynomial.X
  let f := q.comp t
  let a := (u:S)^q.natDegree
  have d : t.natDegree ≠ 0 := by simp [t,natDegree_C_mul_X _ v.ne_zero]
  have ca : IsUnit (C a : S[X]) := (u.isUnit.pow _).map C
  have cv : IsUnit (C (v:S) : S[X]) := v.isUnit.map C
  refine ⟨C a*f,monic_C_mul_of_mul_leadingCoeff_eq_one ?_,?_,?_⟩
  · rw [show f.leadingCoeff=q.leadingCoeff*t.leadingCoeff^q.natDegree from leadingCoeff_comp d,mon.leadingCoeff,
      one_mul,show t.leadingCoeff=(v:S) from leadingCoeff_C_mul_X _]
    simp [a,v,← mul_pow]
  · change IsCoprime (C a*f) (derivative (C a*f))
    rw [derivative_C_mul,isCoprime_mul_units_left ca ca]
    have dt : t.derivative=C (v:S) := by simp [t]
    rw [show derivative f = derivative t * (derivative q).comp t from derivative_comp q t,dt,
      isCoprime_mul_unit_left_right cv]
    exact (show IsCoprime q q.derivative from sep).map (compRingHom t)
  · rw [mul_comp,C_comp,show f.comp (C (u:S)*Polynomial.X) = q.comp (t.comp (C (u:S)*Polynomial.X)) from comp_assoc ..]
    simp [t,v,a,← mul_assoc,← C_mul]

local notation "A₁" => Spec (.of (S[X]))
local notation "π" => Spec.algebraMap S (S[X])
local notation "opn" G:arg => (show (A₁).Opens from PrimeSpectrum.basicOpen G)

variable (k K : Type) [Field k] [Fintype k] [Field K] [Algebra k S] [Algebra K S] [Algebra.Smooth K S]

include K in
/-- On the specified punctured line the torsor z^|k|-z = u*t has a
proper regular marked model over the entire smooth base where u is a unit. -/
theorem scaledLinearTorsor_markedModel (u : Sˣ) (G q : S[X]) (mon : q.Monic) (sep : q.Separable)
    (div : q ∣ G) {n : ℕ} (pow : G ∣ q^n) :
    let c := coverHom k (S[X]) (C (u:S)*Polynomial.X)
    let U := opn G
    ConnectedSpace (show Scheme.{0} from pullback c U.ι) ∧ HasProperMarkedCurveModel (pullback.snd c U.ι ≫ U.ι ≫ (π)) := by
  intro c U
  obtain ⟨h,hm,hs,eq⟩ := exists_monic_separable_scaledMark u q mon sep
  let V := opn h
  let f := lineScale u
  let i := Spec.map f.toRingEquiv.toCommRingCatIso.hom
  have : IsIso i := by dsimp only [i];infer_instance
  have fx : f Polynomial.X = C (u:S)*Polynomial.X := by rw [lineScale_apply,X_comp]
  let old := coverHom k (S[X]) Polynomial.X
  have he : Associated ((poly k (Polynomial.X:S[X])).map f.toRingEquiv) (poly k (C (u:S)*Polynomial.X)) :=
    Associated.of_eq (by simp [poly,fx])
  let e := AdjoinRoot.mapRingEquiv f.toRingEquiv _ _ he
  let j := Spec.map e.toCommRingCatIso.hom
  have : IsIso j := by dsimp only [j];infer_instance
  have base : c ≫ i = j ≫ old := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ (AdjoinRoot.map_of f.toRingEquiv.toRingHom (poly k (Polynomial.X:S[X])) _ he.symm.dvd x).symm))
  have on (x : A₁) : i x ∈ V ↔ x ∈ U := by
    change f h ∉ x.asIdeal ↔ G ∉ x.asIdeal
    rw [lineScale_apply,eq]
    have hu : C ((u:S)^q.natDegree) ∉ x.asIdeal := fun bad ↦
      x.isPrime.ne_top' (x.asIdeal.eq_top_of_isUnit_mem bad ((u.isUnit.pow _).map C))
    simp only [x.isPrime.mul_mem_iff_mem_or_mem,hu,false_or]
    apply not_congr
    exact ⟨fun l ↦ x.asIdeal.mem_of_dvd div l,fun l ↦ x.isPrime.mem_of_pow_mem n (x.asIdeal.mem_of_dvd pow l)⟩
  let m := U.ι ≫ i
  have range : Set.range m = Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    ext y
    obtain ⟨x,rfl⟩ := (asIso i).hom.homeomorph.surjective y
    exact ⟨fun ⟨w,eq⟩ ↦ eq ▸ (on w.val).mpr w.property,fun inside ↦ ⟨⟨x,(on x).mp inside⟩,rfl⟩⟩
  let b := IsOpenImmersion.isoOfRangeEq m V.ι range
  have bfac : b.hom ≫ V.ι = m := IsOpenImmersion.isoOfRangeEq_hom_fac ..
  let a := pullback.map c U.ι old V.ι j b.hom i base bfac.symm
  have : IsIso a := by dsimp only [a];infer_instance
  have fac : a ≫ pullback.snd old V.ι = pullback.snd c U.ι ≫ b.hom := pullback.lift_snd ..
  have scal : i ≫ (π) = (π) := by
    rw [Spec.algebraMap,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes))
  obtain ⟨connected,model⟩ := normalizationAdditive_regularModel k K h h hm hs (dvd_refl h) (n:=1) (by simp)
  have hc : HasProperMarkedCurveModel (pullback.snd old V.ι ≫ V.ι ≫ (π)) := model
  have cover : a ≫ pullback.snd old V.ι ≫ V.ι ≫ (π) = pullback.snd c U.ι ≫ U.ι ≫ (π) := by
    rw [← Category.assoc a,fac,Category.assoc,← Category.assoc b.hom,bfac]
    simp only [m,Category.assoc,scal]
  exact ⟨(asIso a).hom.homeomorph.connectedSpace_iff.mpr connected,cover ▸ hc.precompIso (asIso a)⟩

end DimensionGrowth.Fourier
