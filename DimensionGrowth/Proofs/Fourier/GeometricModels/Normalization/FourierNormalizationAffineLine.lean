/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationChartDescent
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameCovers.RegularDivisorNormalization
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.CodimensionOnePullbackRamification

/-! Relative smoothness of the normalization of a marked affine line
in an actual finite étale cover tamely ramified along its marking. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S] [_root_.IsReduced S]
local notation "D₀" g:arg => normalizationLineMark g
local notation "j₀" g:arg => Scheme.Opens.ι ((D₀ g).support.compl : _)
local notation "π₀" => Spec.algebraMap S (S[X])

/-- On any étale coordinate neighbourhood of the relative affine line,
the normalization of the given tame cover is smooth over the base and
its reduced boundary is étale over the base. -/
theorem normalizationEtaleLine_relative (k : Type) [Field k] [Algebra k S]
    {X : Scheme.{0}} [IsLocallyNoetherian X] (coord : X ⟶ Spec (.of (S[X]))) [Etale coord]
    (D : X.IdealSheafData) (g : S[X]) (mon : g.Monic) (sep : g.Separable)
    (mark : (D.support : Set X)=coord ⁻¹' ((D₀ g).support : Set _))
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (reg : ∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z))
    {Y : Scheme.{0}} (f : Y ⟶ (D.support.compl : X.Opens))
    [IsFinite f] [Etale f] (tame : Stacks.FundamentalGroup.IsTamelyRamifiedInCodimensionOne
      (Scheme.Opens.ι (D.support.compl : X.Opens)) f) :
    let F := f ≫ Scheme.Opens.ι (D.support.compl : X.Opens)
    let π := F.fromNormalization
    let B := (D.comap π).radical
    Smooth (π ≫ coord ≫ (π₀)) ∧ Etale (B.subschemeι ≫ π ≫ coord ≫ (π₀)) := by
  intro F π B
  apply normalizationRelative_of_pointCharts
  intro y
  obtain ⟨A,h,he,v,hv,φ,hA,hr,hreg,hU,hpb,n,e,exps,c,hc⟩ :=
    TameCovers.exists_etale_chart_normalization
      (fun R q ↦ Stacks.FundamentalGroup.pulledBackCover_isTamelyRamifiedInCodimensionOne R q)
      D cart reg f tame (π y)
  obtain ⟨z,hz⟩ : y ∈ Set.range (pullback.fst π h) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨v,hv⟩
  let T (i : Fin n) := Spec (.of (standardTamelyRamifiedAlgebra A φ (e i)))
  let std (i : Fin n) := standardTamelyRamifiedMorphism A φ (e i)
  obtain ⟨i,w,hw⟩ := (sigmaOpenCover T).exists_eq (c.hom z)
  change Sigma.ι T i w=c.hom z at hw
  let q := Sigma.ι T i ≫ c.inv ≫ pullback.fst π h
  have qw : q w=y := by
    change pullback.fst π h (c.inv (Sigma.ι T i w))=y
    have cancel : c.inv (c.hom z)=z := by rw [← Scheme.Hom.comp_apply,c.hom_inv_id]; rfl
    rw [hw,cancel,hz]
  have stdEq : c.hom ≫ Sigma.desc std=pullback.snd π h := hc
  have comp : q ≫ π=std i ≫ h := by
    dsimp only [q]
    simp only [Category.assoc,pullback.condition,←stdEq]
    simp only [Iso.inv_hom_id_assoc]
    rw [←Category.assoc,Sigma.ι_comp_desc]
  have : NeZero (e i) := ⟨(exps i).1.ne'⟩
  let r := Abhyankar.root A φ (e i)
  let C := CommRingCat.of (standardTamelyRamifiedAlgebra A φ (e i))
  let cut := normalizationChartCut C r
  have closed : IsClosedImmersion cut := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have eq : B.comap q=cut.ker := by
    have hregQ : IsRegularRing (C ⧸ Ideal.span {r}) :=
      IsRegularRing.of_ringEquiv (Abhyankar.quotRootEquiv A φ (e i)).symm
    refine Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq _ _
      (Scheme.IdealSheafData.isReduced_subscheme_comap _ q inferInstance)
      (TameCovers.isReduced_subscheme_ker_specMap_quotient C r hregQ)
      (TopologicalSpace.Closeds.ext ?_)
    rw [TameCovers.coe_support_ker_specMap_quotient]
    simp only [B,Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage,
      Scheme.IdealSheafData.support_radical]
    change (q ≫ π) ⁻¹' (D.support : Set _) = _
    rw [comp]
    change (std i) ⁻¹' (h ⁻¹' (D.support : Set _))=_
    rw [TameCovers.preimage_support_eq_zeroLocus _ h φ hpb]
    exact TameCovers.preimage_zeroLocus_standardTamelyRamifiedMorphism (↑A) φ (e i)
  have support := TameCovers.preimage_support_eq_zeroLocus D h φ hpb
  rw [mark] at support
  obtain ⟨sm,et⟩ := normalizationChart_relativeOfSupport k g mon sep A (h ≫ coord)
    inferInstance v φ hr hreg support (e i) (exps i).1 (exps i).2
  refine ⟨T i,q,inferInstance,w,qw,_,cut,closed,eq,?_,?_⟩
  · simpa only [←Category.assoc q π,comp,Category.assoc] using sm
  · simpa only [←Category.assoc q π,comp,Category.assoc] using et

/-- The normalization of the entire marked affine line is relatively
smooth, and the reduced inverse image of its marking is relatively
étale. The normalization and the reduced ideal are those of 0EYH. -/
theorem normalizationAffineLine_relative [IsNoetherianRing S] (k : Type) [Field k] [Algebra k S]
    (g : S[X]) (mon : g.Monic) (sep : g.Separable)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor (D₀ g))
    (reg : ∀ z : (D₀ g).subscheme, IsRegularLocalRing ((D₀ g).subscheme.presheaf.stalk z))
    {Y : Scheme.{0}} (f : Y ⟶ ((D₀ g).support.compl : (Spec (.of (S[X]))).Opens))
    [IsFinite f] [Etale f] (tame : Stacks.FundamentalGroup.IsTamelyRamifiedInCodimensionOne (j₀ g) f) :
    let F := f ≫ (j₀ g)
    let π := F.fromNormalization
    let B := ((D₀ g).comap π).radical
    Smooth (π ≫ (π₀)) ∧ Etale (B.subschemeι ≫ π ≫ (π₀)) := by
  simpa only [Category.id_comp] using normalizationEtaleLine_relative k (𝟙 _) (D₀ g) g mon sep rfl cart reg f tame

end DimensionGrowth.Fourier
