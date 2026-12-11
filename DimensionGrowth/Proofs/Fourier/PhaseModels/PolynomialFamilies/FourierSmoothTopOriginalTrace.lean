/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopPhaseTrace

/-! The mod-two trace criterion for the original marked chart inside the
fixed proper compactification of the entire constructible Fourier fibre. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n e N : ℕ}
  {S C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (dim : affineDim S = e)
  (top : topComponent S C e) {y : Fin e → Poly (Alg k) n} {t : Fin e} {g : Poly (Alg k) e}
local notation "κ" => Alg k
local notation "T₀" => fourierComponentRing S
local notation "T₁" => fourierComponentRing C
local notation "q" => Ideal.Quotient.mkₐ (κ) (vanishingIdeal (κ) C)
local notation "φ" => (aeval (R := κ) ((q) ∘ y)).toRingHom
local notation "R" => Localization.Away g
local notation "B" => Localization.Away ((φ) g)
local notation "b" => Ideal.Quotient.factor (topComponent_minimalPrime dim top).le
local notation "v" => (algebraMap (T₁) (B)).comp (b)
local notation "s" => algebraMap (T₁) (B) ((q) P)
local notation "a₀" => Spec.algebraMap (T₁) (B) ≫ Spec.map (CommRingCat.ofHom (b))
local notation "r" => Ideal.Quotient.mk (vanishingIdeal (κ) S) P

/-- The original full phase cover itself is an integral finite étale chart
over its marked standard affine principal open. -/
theorem FourierPhaseProjectionChartData.ambientTraceParameters
    (chart : FourierPhaseProjectionChartData S C P e N top.2.1 y t g) :
    ∃ db : IsDomain (B), letI := db
      letI := ((algebraMap (T₁) (B)).comp ((algebraMap (κ) (T₁)).comp (algebraMap k (κ)))).toAlgebra
      IsDomain (Cover k (s)) ∧ TopologicalSpace.NoetherianSpace (Spec (.of (Cover k (s)))) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (v))) ∧ g ≠ 0 ∧
      ∃ π : Spec (.of (Cover k (s))) ⟶ Spec (.of (R)), IsFinite π ∧ Etale π ∧
        Spec.algebraMap (B) (Cover k (s)) ≫ Spec.map (CommRingCat.ofHom (v)) ≫ Spec.algebraMap (κ) (T₀) =
          π ≫ Spec.algebraMap (κ) (R) := by
  have := top.2.1
  have : IsDomain (T₁) := inferInstanceAs (IsDomain (_ ⧸ vanishingIdeal (κ) C))
  have smooth := chart.smoothCover
  obtain ⟨_,_,_,_,openMap,_⟩ := chart.ambientPrincipal dim top
  obtain ⟨_,_,nzg,_,_,_,_,nz,fin,et,_,_,domain⟩ := chart
  have db : IsDomain (B) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  have : IsDomain (Cover k (s)) := domain
  have eq : Spec.algebraMap (T₁) (B) ≫ Spec.map (CommRingCat.ofHom (b)) = Spec.map (CommRingCat.ofHom (v)) := by
    rw [← Spec.map_comp]; rfl
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (v))) := eq ▸ openMap
  let := ((algebraMap (T₁) (B)).comp ((algebraMap (κ) (T₁)).comp (algebraMap k (κ)))).toAlgebra
  let f := IsLocalization.Away.map (R) (B) (φ) g
  have scalar : Spec.map (CommRingCat.ofHom (v)) ≫ Spec.algebraMap (κ) (T₀) =
      Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap (Poly (κ) e) (R) ≫ Spec.algebraMap (κ) (Poly (κ) e) := by
    simp only [Spec.algebraMap,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change algebraMap (T₁) (B) ((b) (algebraMap (κ) (T₀) c)) =
      f (algebraMap (Poly (κ) e) (R) (MvPolynomial.C c))
    dsimp only [f,IsLocalization.Away.map]
    rw [IsLocalization.map_eq]
    simp
    rfl
  have := smooth.2.2.1
  let h := Spec.algebraMap (B) (Cover k (s))
  let h' := Spec.map (CommRingCat.ofHom f)
  have : Module.Finite (B) (Cover k (s)) := Module.Finite.of_basis (finiteEtale_fibre k (B) (s)).2.some
  have : IsFinite h := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale h := (siteObject k (s) (finiteEtale_fibre k (B) (s)).1).prop
  have : IsFinite h' := fin
  have : Etale h' := et
  have over : h ≫ Spec.map (CommRingCat.ofHom (v)) ≫ Spec.algebraMap (κ) (T₀) =
      (h ≫ h') ≫ Spec.algebraMap (κ) (R) := by
    rw [Category.assoc,scalar]
    congr 1
    change h' ≫ _ = h' ≫ _
    congr 1
    rw [Spec.algebraMap,Spec.algebraMap,Spec.algebraMap,← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (IsScalarTower.algebraMap_apply (κ) (Poly (κ) e) (R) x).symm
  exact ⟨db,domain,smooth.2.2.1,inferInstance,nzg,h ≫ h',inferInstance,inferInstance,over⟩

/-- The actual full additive phase cover over the original chart is already
finite étale over its standard affine principal open. Applying the
mod-two pairing there gives specialization on the given ambient model in
degree twice the chart dimension. -/
theorem FourierPhaseProjectionChartData.ambientTop_of_finiteEtaleTrace
    (chart : FourierPhaseProjectionChartData S C P e N top.2.1 y t g)
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r)) (odd : 2 < ringChar k)
    (trace : FourierFiniteEtaleAffineTrace (κ) e 2 False) :
    ∃ db : IsDomain (B), letI := db
      letI := ((algebraMap (T₁) (B)).comp ((algebraMap (κ) (T₁)).comp (algebraMap k (κ)))).toAlgebra
      ∃ ou : IsOpenImmersion (Spec.map (CommRingCat.ofHom (v))), letI := ou
        ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
          IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
            (limit (topTwistAdicDiagram (k := k) (s) (Spec.map (CommRingCat.ofHom (v)) ≫ M.base.j) (2*e)))) := by
  obtain ⟨db,domain,noeth,ou,nz,π,fin,et,base⟩ := chart.ambientTraceParameters dim top
  let := ((algebraMap (T₁) (B)).comp ((algebraMap (κ) (T₁)).comp (algebraMap k (κ)))).toAlgebra
  exact ⟨db,ou,M.topDegree_of_finiteEtaleTrace (r) (v) (s) rfl nz π base odd trace⟩

/-- Mod-two cohomology of the original sheaf restricted to the marked
chart embeds in the two-element group on the same compactification. -/
theorem FourierPhaseProjectionChartData.ambientTopLevel_modTwoEmbedding
    (chart : FourierPhaseProjectionChartData S C P e N top.2.1 y t g)
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r))
    [Nontrivial (T₀)] (trace : FourierFiniteEtaleAffineTrace (κ) e 2 False) :
    letI := ((algebraMap (κ) (T₀)).comp (algebraMap k (κ))).toAlgebra
    letI := (chart.ambientPrincipal dim top).choose_spec.choose_spec.2.2.1
    let F := levelSheaf (r) (finiteEtale_fibre k (T₀) (r)).1 1
    Nonempty (compactCohomology ((a₀) ≫ M.base.j) ((arithmeticPullback (a₀) (ModuleCat.{0} (Level k 1))).obj F)
      (2*e) ↪ ZMod 2) := by
  dsimp only
  obtain ⟨db,domain,noeth,ou,nz,π,fin,et,base⟩ := chart.ambientTraceParameters dim top
  let := ((algebraMap (T₁) (B)).comp ((algebraMap (κ) (T₁)).comp (algebraMap k (κ)))).toAlgebra
  let := ((algebraMap (κ) (T₀)).comp (algebraMap k (κ))).toAlgebra
  have eq : (a₀) = Spec.map (CommRingCat.ofHom (v)) := by rw [← Spec.map_comp]; rfl
  obtain ⟨i,oi,sq,shapiro⟩ := M.compactShapiro (r) (v) (s) rfl
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  have fac : i ≫ M.finiteMap ≫ M.base.p = π ≫ Spec.algebraMap (κ) (R) := by
    rw [← Category.assoc,← sq.w,Category.assoc,Category.assoc,M.base.obj.ι_π]
    exact base
  obtain ⟨tr,inj,_⟩ := fourierFiniteEtaleAffineTrace_onModel trace nz π i (M.finiteMap ≫ M.base.p) fac
  let cmp := fourierAmbientRestrictedLevelEquiv (k := k) (r) (v) (fun _ ↦ rfl) (s) rfl
    (Spec.map (CommRingCat.ofHom (v)) ≫ M.base.j) 1 (2*e)
  let ext := (fourierStacksConstantCompactEquiv i (ZMod 2) (2*e)).trans (fourierStacksConstantCompactExtEquiv i _ _)
  let f := cmp.trans ((shapiro 1 (2*e)).some.trans ext)
  have h : Nonempty (_ ↪ ZMod 2) := ⟨⟨tr ∘ f,inj.comp f.injective⟩⟩
  convert h using 1
  simp only [eq]

end DimensionGrowth
