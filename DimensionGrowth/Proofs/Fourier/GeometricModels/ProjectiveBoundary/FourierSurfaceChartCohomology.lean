/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSurfaceCurveBoundary
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleAdicPhase

/-! The marked component charts of a constructible surface compute its
actual binary degree-four groups on the original common proper model.
Only the compact top group of a smooth surface enters the specialization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {k : Type} [Field k] [Fintype k] [NeZero (2:Alg k)] {n N : ℕ}
    {S : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (dim : affineDim S = ↑(2:ℕ))
local notation "κ" => Alg k
local notation "A₀" => fourierComponentRing S
local notation "J₀" => {C | topComponent S C 2}
local notation "V" => Spec (.of (A₀))
local notation "M₀" => ModuleCat.{0} (Integral k)
local notation "Sh" => Sheaf (V).smallEtaleTopology (M₀)
local notation "r₀" => Ideal.Quotient.mk (vanishingIdeal (κ) S) P

/-- The whole original cut surface and its marked disjoint charts use
the same proper model, in degree four and every higher degree. -/
def fourierSurface_cutMarkedUnion (y : (J₀) → Fin 2 → Poly (κ) n) (t : (J₀) → Fin 2)
    (g : (J₀) → Poly (κ) 2) (charts : ∀ C, FourierPhaseProjectionChartData S C.val P 2 N C.property.2.1 (y C) (t C) (g C))
    [IsOpenImmersion (Sigma.desc (fun C : (J₀) ↦ fourierChartInClosure (e:=2) dim C (y C) (g C)))]
    {X : Scheme.{0}} (j : (V) ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of (κ))) [IsProper p]
    (over : j ≫ p=Spec.algebraMap (κ) (A₀)) (L : (Sh) ⥤ (Sh)) (cut : FourierFiniteCut L) (a d : ℕ) :
    let v := fun C : (J₀) ↦ fourierChartInClosure (e:=2) dim C (y C) (g C)
    let F := L.obj ((fourierAmbientIntegralLevels (e:=1) dim P).obj ⟨a⟩)
    let o := Sigma.desc v
    (fourierCompactModuleFunctor j (Integral k) (d+4)).obj F ≅
      (fourierCompactModuleFunctor (o ≫ j) (Integral k) (d+4)).obj ((arithmeticPullback o (M₀)).obj F) := by
  intro v F o
  classical
  let := fourierAmbientRing_nontrivial (e:=1) dim
  let := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  have : Finite (J₀) := (fourier_topComponents_finite S dim).to_subtype
  let U (C : (J₀)) := (Arrow.mk (v C)).left
  have union : Set.range o=⋃ C,Set.range (v C) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨⟨C,a⟩,rfl⟩ := (sigmaMk U).surjective z
      rw [sigmaMk_mk]
      exact Set.mem_iUnion.mpr ⟨C,a,(congrArg (fun m : U C ⟶ (V) ↦ m a) (Sigma.ι_comp_desc v C)).symm⟩
    · intro hx
      obtain ⟨C,a,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨Sigma.ι U C a,congrArg (fun m : U C ⟶ (V) ↦ m a) (Sigma.ι_comp_desc v C)⟩
  apply Classical.choice
  obtain ⟨b,parts,bound⟩ := fourierPhaseCharts_closedBoundary (e:=1) dim y t g charts
  let I := vanishingIdeal (κ) S
  let D := (I ⊔ Ideal.span (Set.range b)).radical
  let φ := Ideal.Quotient.factor (show I≤D from le_sup_left.trans Ideal.le_radical)
  let : Algebra k (Poly (κ) n ⧸ D) := ((algebraMap (κ) _).comp (algebraMap k (κ))).toAlgebra
  obtain ⟨closed,out⟩ := phaseBoundary_reducedClosedImmersion I b
  have outside : Set.range (Spec.map (CommRingCat.ofHom φ))=(Set.range o)ᶜ := by
    rw [union]
    change Set.range (PrimeSpectrum.comap φ)=_
    exact out.trans (congrArg (fun s : Set (PrimeSpectrum (A₀)) ↦ sᶜ)
      (Set.iUnion_congr fun C ↦ (parts C).2.symm))
  have scalarK (x : (κ)) : φ (algebraMap (κ) (A₀) x)=algebraMap (κ) (Poly (κ) n ⧸ D) x := rfl
  have scalark (x : k) : φ (algebraMap k (A₀) x)=algebraMap k (Poly (κ) n ⧸ D) x := rfl
  let E := fourierSurface_cutModuleExcision D (Ideal.radical_isRadical _) bound.2 φ scalarK scalark o outside j p over (r₀) L cut a d
  exact ⟨E⟩

/-- The underlying additive groups are the product over the marked components. -/
def fourierSurface_cutChartProduct (y : (J₀) → Fin 2 → Poly (κ) n) (t : (J₀) → Fin 2)
    (g : (J₀) → Poly (κ) 2) (charts : ∀ C, FourierPhaseProjectionChartData S C.val P 2 N C.property.2.1 (y C) (t C) (g C))
    [∀ C : (J₀),IsOpenImmersion (fourierChartInClosure (e:=2) dim C (y C) (g C))]
    {X : Scheme.{0}} (j : (V) ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of (κ))) [IsProper p]
    (over : j ≫ p=Spec.algebraMap (κ) (A₀)) (L : (Sh) ⥤ (Sh)) (cut : FourierFiniteCut L) (a d : ℕ) :
    let v := fun C : (J₀) ↦ fourierChartInClosure (e:=2) dim C (y C) (g C)
    let F := L.obj ((fourierAmbientIntegralLevels (e:=1) dim P).obj ⟨a⟩)
    compactCohomology j F (d+4) ≃+ ∀ C,compactCohomology (v C ≫ j) ((arithmeticPullback (v C) (M₀)).obj F) (d+4) := by
  intro v F
  have : Finite (J₀) := (fourier_topComponents_finite S dim).to_subtype
  have : IsOpenImmersion (Sigma.desc v) := isOpenImmersion_sigmaDesc _ v (fourierChartInClosure_disjoint dim y t g charts)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have : ∀ C, QuasiCompact (v C ≫ j) := fun C ↦ by
    have := (v C ≫ j).isOpenEmbedding.isInducing.noetherianSpace
    infer_instance
  let E := fourierSurface_cutMarkedUnion dim y t g charts j p over L cut a d
  exact E.toLinearEquiv.toAddEquiv.trans (compactCohomology_commonModelBranches v j p F (d+2))

/-- For surfaces the genuine Artin–Schreier tower requires only the
smooth surface top Ext calculation. Its full one-dimensional boundary
is excised by binary curve cohomology. -/
theorem fourierSurfaceCutCompact_phaseTop (M : FourierAmbientCoverModel (k:=k) (K:=(κ)) (r₀))
    (y : (J₀) → Fin 2 → Poly (κ) n) (t : (J₀) → Fin 2) (g : (J₀) → Poly (κ) 2)
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P 2 N C.property.2.1 (y C) (t C) (g C))
    (actual : ∀ C, FourierAmbientChartCohomology (P:=P) (y:=y C) (g:=g C) (e:=2) dim C.property M)
    (L : (Sh) ⥤ (Sh)) (cut : FourierFiniteCut L)
    (agrees : ∀ a : ℕ, ∀ C, let F := (fourierAmbientIntegralLevels (e:=1) dim P).obj ⟨a⟩
      let res := arithmeticPullback (fourierChartInClosure (e:=2) dim C (y C) (g C)) (M₀)
      Nonempty (res.obj (L.obj F) ≅ res.obj F))
    (large : 2^Nat.card (J₀)<ringChar k) (degree : FourierStacksExtTopDegree (κ) 2) :
    let tower := fourierAmbientCutCompactDiagram (P:=P) (e:=1) dim M L 4
    (∀ a : ℕ,Nonempty (tower.obj ⟨a⟩ ≃+ ((J₀) → ZMod (2^a)))) ∧
    ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ),ψ≠1 →
      IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit tower)) := by
  let := fourierAmbientRing_nontrivial (e:=1) dim
  let := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  have : Finite (J₀) := (fourier_topComponents_finite S dim).to_subtype
  let v (C : (J₀)) := fourierChartInClosure (e:=2) dim C (y C) (g C)
  have opn (C : (J₀)) : IsOpenImmersion (v C) := by
    exact ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  let E := fourierAmbientIntegralLevels (e:=1) dim P
  let tower := fourierAmbientCutCompactDiagram (P:=P) (e:=1) dim M L 4
  have groups (a : ℕ) : Nonempty (tower.obj ⟨a⟩ ≃+ ((J₀) → ZMod (2^a))) := by
    let T := Level k a
    let H (C : (J₀)) := extensionByZero (v C ≫ M.base.j) (Integral k) ⋙
      sheafCompose M.base.Xbar.smallEtaleTopology (forget₂ (M₀) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ 4
    let G := levelSheaf (r₀) (finiteEtale_fibre k (A₀) (r₀)).1 a
    let out := fourierSurface_cutChartProduct dim y t g charts M.base.j M.base.p M.base.obj.ι_π L cut a 0
    refine ⟨out.trans (AddEquiv.piCongrRight fun C ↦ ?_)⟩
    apply Classical.choice
    obtain ⟨db,opn,_,group⟩ := (actual C).1
    let iso := (agrees a C).some ≪≫ (fourierPullbackRestrictCoeff (modPow k a) (v C)).app G
    let h := (H C).mapIso iso
    let G' := (arithmeticPullback (v C) (ModuleCat.{0} T)).obj G
    let H' := sheafCompose M.base.Xbar.smallEtaleTopology (forget₂ (M₀) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ 4
    let c := H'.mapIso (fourierCompactRestrictionIso (v C ≫ M.base.j) (modPow k a) G')
    exact ⟨h.addCommGroupIsoToAddEquiv.trans (c.addCommGroupIsoToAddEquiv.trans (group degree a).some)⟩
  exact ⟨groups,fourierIntegralTower_specialize tower groups large⟩

end DimensionGrowth
