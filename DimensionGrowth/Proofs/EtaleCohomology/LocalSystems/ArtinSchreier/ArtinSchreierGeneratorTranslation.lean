/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryFirst
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilConstantFieldAction
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeneratorCompactification

/-! Translation of the Artin–Schreier generator as a scheme automorphism
of its smooth proper compactification. Its restriction to the affine line
is the polynomial substitution `z ↦ z+a`. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial HomogeneousLocalization
namespace DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K]
local notation "g" => MvPolynomial.homogeneousSubmodule (Fin 2) K
abbrev generatorAffineTranslation (a : K) := Spec.map (algEquivAevalXAddC a).toRingEquiv.toCommRingCatIso.hom

theorem generatorProjectiveTranslation_exists (a : K) : ∃ e : Proj g ≅ Proj g,
    e.hom ≫ lineBase K = lineBase K ∧ parameterLineChart K ≫ e.hom = generatorAffineTranslation a ≫ parameterLineChart K := by
  have : IsIntegral (Proj g) := lineIntegral K
  have : IsProper (lineBase K) := lineProper K
  have : SmoothOfRelativeDimension 1 (lineBase K) := lineSmooth K
  let i := generatorAffineTranslation a ≫ parameterLineChart K
  apply smoothCurve_compactificationIso (parameterLineChart K) i (lineBase K) (lineBase K)
    (lineDimension K).le (lineDimension K).le
  rw [chart_over,show i=generatorAffineTranslation a ≫ parameterLineChart K from rfl,Category.assoc,chart_over,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun c ↦ ((algEquivAevalXAddC a).commutes c).symm

/-- Translation on the complete generator line, including the point at infinity. -/
def generatorProjectiveTranslation (a : K) : Proj g ≅ Proj g := (generatorProjectiveTranslation_exists a).choose

/-- On the finite chart the translation acts by polynomial substitution
`z ↦ z+a`, as an equality of scheme morphisms. -/
theorem generatorProjectiveTranslation_chart (a : K) :
    parameterLineChart K ≫ (generatorProjectiveTranslation a).hom =
      Spec.map (CommRingCat.ofHom (algEquivAevalXAddC a).toRingHom) ≫ parameterLineChart K :=
  (generatorProjectiveTranslation_exists a).choose_spec.2

/-- The residue-field point with generator value `z` is sent to the point at `z+a`. -/
theorem generatorProjectiveTranslation_closedPoint (a z : K) :
    (generatorProjectiveTranslation a).hom (parameterLineChart K (parameterClosedPoint K z)) =
      parameterLineChart K (parameterClosedPoint K (z+a)) := by
  change (parameterLineChart K ≫ (generatorProjectiveTranslation a).hom) (parameterClosedPoint K z) = _
  rw [generatorProjectiveTranslation_chart]
  apply congrArg (parameterLineChart K)
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro p
  change ((algEquivAevalXAddC a) p).eval z = 0 ↔ p.eval (z+a) = 0
  change (p.comp (X+C a)).eval z=0 ↔ _
  simp

/-- The unique point outside the affine generator chart is fixed. -/
theorem generatorProjectiveTranslation_infinity (a : K) :
    (generatorProjectiveTranslation a).hom (parameterInfinity K) = parameterInfinity K := by
  apply (notMem_parameterLineChart_iff K _).mp
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := (Scheme.homeoOfIso (asIso (generatorAffineTranslation a))).surjective y
  have eq := congrArg (fun f : Spec (.of K[X]) ⟶ Proj g ↦ f x) (generatorProjectiveTranslation_chart a)
  have same := (Scheme.homeoOfIso (generatorProjectiveTranslation a)).injective (eq.trans hy)
  exact ((notMem_parameterLineChart_iff K _).mpr rfl) ⟨x,same⟩

/-- The translation used to pull functions back. -/
theorem generatorProjectiveTranslation_inv (a : K) :
    (generatorProjectiveTranslation a).inv = (generatorProjectiveTranslation (-a)).hom := by
  have : IsIntegral (Proj g) := lineIntegral K
  have : IsProper (lineBase K) := lineProper K
  have over (v : K) := (generatorProjectiveTranslation_exists v).choose_spec.1
  apply ext_of_isDominant_of_isSeparated (lineBase K) _ (parameterLineChart K) _
  · exact ((Iso.inv_comp_eq (generatorProjectiveTranslation a)).mpr (over a).symm).trans (over (-a)).symm
  · apply (cancel_mono (generatorProjectiveTranslation a).hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,generatorProjectiveTranslation_chart,
      Category.assoc,generatorProjectiveTranslation_chart,← Category.assoc,← Spec.map_comp]
    have h : (CommRingCat.ofHom (algEquivAevalXAddC a).toRingHom) ≫
        CommRingCat.ofHom (algEquivAevalXAddC (-a)).toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro q
      change algEquivAevalXAddC (-a) (algEquivAevalXAddC a q) = q
      rw [← algEquivAevalXAddC_symm,AlgEquiv.symm_apply_apply]
    rw [h,Spec.map_id,Category.id_comp]

section GeneratorOpen
open ArtinSchreierTwist
variable (k : Type) [Field k] [Fintype k] [Algebra k K] (D : K[X])
local notation "q" => Fintype.card k
local notation "T" => (X ^ q - X : K[X])
local notation "A" => Localization.Away D
local notation "B" => Localization.Away (D.comp T)
local notation "iA" => algebraMap K[X] A
local notation "iB" => algebraMap K[X] B
local notation "r" => iA X
local notation "E" => Cover k r
local notation "z" => generator k r
local notation "inc" => AdjoinRoot.of (equation k r)
local notation "ι" => algebraMap k K

/-- On the actual Artin–Schreier ring over the discriminant open, the
translation extends its specified deck substitution on the generator. -/
theorem generatorCompactOpen_deck (a : k) :
    Spec.map (CommRingCat.ofHom (deck k r a).val) ≫ generatorCompactOpen K k D =
      generatorCompactOpen K k D ≫ (generatorProjectiveTranslation (ι a)).hom := by
  let e := (parameterCover_localization k D).choose
  let v := e.symm.toRingHom.comp (iB)
  have evC (c : K) : v (C c) = inc (iA (C c)) := by
    apply e.injective
    have h := (parameterCover_localization k D).choose_spec.1 (C c)
    rw [C_comp] at h
    exact (e.apply_symm_apply _).trans h.symm
  have evX : v X = z := e.symm_apply_eq.mpr (parameterCover_localization k D).choose_spec.2.symm
  let δ := (deck k r a).val
  have eq : δ.comp v = v.comp (algEquivAevalXAddC (ι a)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change δ (v (C c)) = v ((algEquivAevalXAddC (ι a)) (C c))
      rw [show (algEquivAevalXAddC (ι a)) (C c) = C c from (algEquivAevalXAddC (ι a)).commutes c,evC]
      exact DFunLike.congr_fun (deck k r a).property _
    · change δ (v X) = v ((algEquivAevalXAddC (ι a)) X)
      rw [evX,deck_generator,algEquivAevalXAddC_apply,Polynomial.aeval_X,map_add,evX,evC]
      rfl
  have chart : generatorCompactOpen K k D = Spec.map (CommRingCat.ofHom v) ≫ parameterLineChart K := by
    change Spec.map _ ≫ Spec.map _ ≫ _ = _
    rw [← Category.assoc,← Spec.map_comp]
    rfl
  let d := Spec.map (CommRingCat.ofHom δ)
  let w := Spec.map (CommRingCat.ofHom v)
  let h := Spec.map (CommRingCat.ofHom (algEquivAevalXAddC (ι a)).toRingHom)
  have affine : d ≫ w = w ≫ h := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext eq)
  rw [chart,Category.assoc,generatorProjectiveTranslation_chart]
  change d ≫ w ≫ parameterLineChart K = w ≫ h ≫ parameterLineChart K
  rw [← Category.assoc d,affine,Category.assoc]


variable [IsAlgClosed K]

/-- In any of the chosen coordinate origins of the finite root orbits,
translation by `a` adds `a` to the constant-field label. -/
theorem generatorProjectiveTranslation_boundaryDeck (nz : D ≠ 0) (a : k)
    (y : Option ({b : K // b ∈ D.roots} × k)) :
    (generatorProjectiveTranslation (ι a)).hom ((generatorCompactOpen_boundaryEquiv K k D nz y).val) =
      (generatorCompactOpen_boundaryEquiv K k D nz (y.map (fun p ↦ (p.1,p.2+a)))).val := by
  cases y with
  | none => exact generatorProjectiveTranslation_infinity _
  | some y =>
    rcases y with ⟨b,i⟩
    let labels := artinSchreierBoundaryRoots K k D nz
    change (generatorProjectiveTranslation (ι a)).hom (parameterLineChart K (parameterClosedPoint K (labels (b,i)).val)) =
      parameterLineChart K (parameterClosedPoint K (labels (b,i+a)).val)
    rw [generatorProjectiveTranslation_closedPoint]
    apply congrArg (fun w ↦ parameterLineChart K (parameterClosedPoint K w))
    change (_ + ι i) + ι a = _ + ι (i+a)
    rw [map_add,add_assoc]

end GeneratorOpen

end DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
