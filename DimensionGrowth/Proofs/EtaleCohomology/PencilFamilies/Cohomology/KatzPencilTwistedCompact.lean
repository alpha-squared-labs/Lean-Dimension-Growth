/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilTwistedStalk
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzLisseStalkCompactTwo
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkPointRestriction
import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveInteriorExcision

/-! Katz's top compact group for the inverse image of the actual arithmetic
pencil sheaf on a cofinite open of the geometric parameter line. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine AffineEtaleStalk
open DimensionGrowth.Fourier EllipticArtinSchreier ArtinSchreierInfinity KloostermanPolynomialCover
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosed K]
    {n r : ℕ} (P : ProjectivePencil k n r) (i : ℕ) (S : Type) [Field S] [Finite S] [CharP S 2]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] [NeZero (2 : GenericPoint K)] [NeZero (2 : K)]
    {U : Scheme.{0}} [IrreducibleSpace U] (u : U ⟶ Spec (CommRingCat.of (Polynomial K))) [IsOpenImmersion u]
local notation "j" => u ≫ parameterLineChart K
local notation "L" => RatFunc K
local notation "E" => GenericPoint K
local notation "Ω" => AlgebraicClosure (L)
local notation "x₀" => curveGeometricGenericPoint K (j)
local notation "param" => Polynomial.eval₂RingHom (algebraMap k (L)) RatFunc.X
local notation "src" t:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv t)).op
local notation "geom" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "M" => ModuleCat.{0} S

/-- On every cofinite lisse open the original residual twist itself has
vanishing top compact cohomology. The inverse image uses the arithmetic
polynomial parameter before extending scalars to the geometric field. -/
theorem hasTrivialFiniteWildAction.actualTwistedCompactTwo [Finite (punctures K (j))]
    (h : P.hasTrivialFiniteWildAction p) (ψ : AddChar k S) (nt : ψ ≠ 1)
    {level : ℕ} (lc : ftlcProperty U S (liftedResidualSystem
      ((arithmeticPullback (u ≫ (geom)) (M)).obj (P.residualTwistedSheaf i S ψ level)))) :
    Subsingleton ((fourierCompactModuleFunctor (j) S 2).obj
      ((arithmeticPullback (u ≫ (geom)) (M)).obj (P.residualTwistedSheaf i S ψ level))) := by
  let F := P.residualTwistedSheaf i S ψ level
  obtain ⟨O,above⟩ := existsProlongation («E» := E) (infinity K).valuationSubring
  obtain ⟨t,g,c,_,_,non,scalar⟩ := h.residualTwistedStalk P i S K ψ nt O above level
  let b := g.liftNormal (Ω)
  have sc : ∀ v, (pointMap (param) b).sheafFiber.app F v = c • v := by
    apply stalkScalar_of_restrictNormal («E» := E) (param) F b c
    simpa only [b,AlgEquiv.restrict_liftNormal] using scalar
  let s : Spec (.of (Ω)) ⟶ U := (x₀).hom
  let q := Spec.map (CommRingCat.ofHom ((algebraMap (L) (Ω)).comp (param)))
  let a := smallEtalePointHom U (⟨(src b).hom,sourceAut_fixesCurveGenericPoint K (j) b⟩ :
    GeometricPoint.Hom (x₀) (x₀))
  have gp : puncturedLineGenericPoint K (j) ≫ u = Spec.map (CommRingCat.ofHom
      (algebraMap (Polynomial K) (L))) := by
    apply (cancel_mono (parameterLineChart K)).mp
    rw [Category.assoc]
    exact puncturedLineGenericPoint_comp K (j)
  have proj : s ≫ u ≫ (geom) = q := by
    change (Spec.map _ ≫ puncturedLineGenericPoint K (j)) ≫ u ≫ (geom) = q
    rw [Category.assoc,← Category.assoc (puncturedLineGenericPoint K (j)),gp,← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro z
      change (algebraMap (L) (Ω)) ((algebraMap (Polynomial K) (L)) (Polynomial.map (algebraMap k K) (Polynomial.C z))) =
        (algebraMap (L) (Ω)) (Polynomial.eval₂ (algebraMap k (L)) RatFunc.X (Polynomial.C z))
      rw [Polynomial.map_C,Polynomial.eval₂_C,Polynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K (Polynomial K) (L),← IsScalarTower.algebraMap_apply k K (L)]
    · simp [RatFunc.algebraMap_X]
  let e := (arithmeticPointStalkIso (A := M) s (u ≫ (geom)) q proj).app F
  have eq := arithmeticPointStalkIso_pointMap s (u ≫ (geom)) q proj a (pointMap («Ω» := Ω) (param) b)
    (src b).hom (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) F
  apply lisseCompactTwo_of_fixedStalk (j) _ lc b
  intro z fixed
  obtain ⟨w,rfl⟩ := e.symm.toLinearEquiv.surjective z
  have m : e.inv ((pointMap (param) b).sheafFiber.app F w) = e.inv w :=
    (ConcreteCategory.congr_hom eq w).symm.trans fixed
  have m' := e.symm.toLinearEquiv.injective m
  rw [sc] at m'
  have ann : (c-1) • w = 0 := by rw [sub_smul,one_smul,m',sub_self]
  rw [(smul_eq_zero.mp ann).resolve_left (sub_ne_zero.mpr non),map_zero]

/-- Filling all finite punctures gives the vanishing for the actual
twisted higher direct image on the entire geometric affine line. -/
theorem hasTrivialFiniteWildAction.actualTwistedLineCompactTwo [Finite (punctures K (j))]
    [Finite {x : Spec (CommRingCat.of (Polynomial K)) // x ∉ Set.range u}]
    (h : P.hasTrivialFiniteWildAction p) (ψ : AddChar k S) (nt : ψ ≠ 1)
    {level : ℕ} (lc : ftlcProperty U S (liftedResidualSystem
      ((arithmeticPullback (u ≫ (geom)) (M)).obj (P.residualTwistedSheaf i S ψ level)))) :
    Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) S 2).obj
      ((arithmeticPullback (geom) (M)).obj (P.residualTwistedSheaf i S ψ level))) := by
  let F := P.residualTwistedSheaf i S ψ level
  have := h.actualTwistedCompactTwo P i S u ψ nt lc
  have : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
  let e := (arithmeticPullbackComp (M) u (geom)).app F
  let J := fourierCompactModuleFunctor (j) S 2
  let b := (compactCohomology_cofiniteInterior u (parameterLineChart K) (lineBase K)
    ((arithmeticPullback (geom) (M)).obj F) 0).trans (J.mapIso e.symm).toLinearEquiv.toAddEquiv
  exact b.toEquiv.subsingleton

end DimensionGrowth.Katz.ProjectivePencil
