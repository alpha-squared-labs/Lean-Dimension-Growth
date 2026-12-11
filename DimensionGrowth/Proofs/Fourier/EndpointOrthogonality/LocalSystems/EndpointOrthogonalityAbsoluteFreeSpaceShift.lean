/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityFreeSpaceBoundaryModel
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactPointGroups
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactTowerLeray
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterShiftScalars

/-! Absolute cohomology on one compactification of the entire free space,
compared to the prescribed compactification of the incidence parameters. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {A R : Type} [CommRing A] [Algebra K A] [CommRing R]
  (D : TauCeti.Compactification (Spec.algebraMap K A)) (f : ℕ)
local notation "C" => freeSpaceLineModel K A f
local notation "g" => Spec.algebraMap K A
local notation "π" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* Poly A f))
local notation "E" a:arg => extensionByZero a R
local notation "H" a:arg d:arg => fourierCompactModuleFunctor a R d

/-- The compact module shift on an actual absolute model of the source.
The same model works for every degree and every transition of the diagram. -/
theorem absoluteFreeSpaceShift {J : Type*} [Category* J] (F : J ⥤ ModSheaf (Spec (.of (Poly A f))) R)
    (G : J ⥤ ModSheaf (Spec (.of A)) R) (n : ℕ)
    (ann : ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj z) = 0)
    (top : F ⋙ chartCompactHigherImage (C) R n ≅ G)
    (off : ∀ d : ℕ, d ≠ n → IsZero (F ⋙ chartCompactHigherImage (C) R d)) :
    ∃ M : TauCeti.Compactification ((π) ≫ (g)), (CompactModelTower K D.p → CompactModelTower K M.p) ∧
      (∀ d < n, IsZero (F ⋙ H M.j d)) ∧
      ∀ t : ℕ, Nonempty (F ⋙ H M.j (n+t) ≅ G ⋙ H D.j t) := by
  obtain ⟨W,i,_,_,p,_,sq,boundary,cert⟩ := freeSpaceParameterExtension K A D.j D.p D.obj.ι_π R f
  let V := openParameterCompactification (C) sq
  let M := TauCeti.Compactification.ofHom V.j (V.p ≫ D.p) (by
    rw [← Category.assoc,V.obj.ι_π,Category.assoc,D.obj.ι_π])
  let T := F ⋙ (E (C).j)
  have : (E i).IsLeftAdjoint := (extensionByZeroAdjunction i).isLeftAdjoint
  have : PreservesBinaryBiproducts (E i) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (E i).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let comparison (d : ℕ) := openParameterHigherTower sq T d (by
    intro z x hx
    obtain ⟨m,pos,kill⟩ := compactInterior_annihilator (C) F ann z
    exact boundary ((E i).obj (T.obj z)) m pos (coefficientAnnihilator_map (E i) kill)
      (extensionByZero_boundary i (T.obj z)) d x hx)
  let shift := openCompactConcentration (C) sq F n G top off comparison
  let Φ := (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber (A := ModuleCat.{0} R)
  have low (d : ℕ) (hd : d < n) : IsZero (F ⋙ H M.j d) := by
    apply (Functor.isZero_iff _).mpr
    intro z
    let L := (E V.j).obj (F.obj z)
    let N := (E D.j).obj (G.obj z)
    let c := compactParameterShiftedHigher V.p D.p L N n (shift.app z) d
    have : ((relativeImage D.p R).obj N).IsGE 0 := boundedRightDerived_nonnegative (push D.p R) N
    have zero := DerivedCategory.Plus.isZero_homology_of_isGE ((relativeImage D.p R).obj N) 0 ((d : ℤ)-n) (by omega)
    have : Φ.Additive := Φ.additive_of_preserves_binary_products
    exact (Φ.map_isZero (zero.of_iso c)).of_iso ((compactModulePoint M R d).app (F.obj z))
  refine ⟨M,cert,low,fun t ↦ ?_⟩
  let e := compactTower_compositeHigher V D.p R F (G ⋙ (E D.j)) n shift t
  let a := Functor.isoWhiskerLeft F (compactModulePoint M R (n+t))
  let b := Functor.isoWhiskerLeft G (compactModulePoint D R t)
  exact ⟨a ≪≫ Functor.isoWhiskerRight e Φ ≪≫ b.symm⟩

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Ω" => Alg k
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "A" => chartRing (Z)
local notation "P" => MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l)
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "π" => freeChartProjection (Z) f
local notation "Λ" => Integral k
local notation "H" a:arg d:arg => fourierCompactModuleFunctor a (Λ) d

/-- On the entire nonempty original incidence chart, any compactification of
the residual parameters is matched by an absolute compactification of the
initial phase, with shift twice the number of free coordinates. -/
theorem closedIncidence_absoluteCompactShift [Nontrivial (A)] [NeZero (2 : Ω)] :
    letI : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ∀ C : TauCeti.Compactification (Spec.algebraMap Ω (A)),
      ∃ M : TauCeti.Compactification ((π) ≫ Spec.algebraMap Ω (A)),
        (CompactModelTower Ω C.p → CompactModelTower Ω M.p) ∧
        (∀ d < 2*f, IsZero (fourierIntegralLevelDiagram (k := k) (P) ⋙ H M.j d)) ∧ ∀ q : ℕ,
        Nonempty (fourierIntegralLevelDiagram (k := k) (P) ⋙ H M.j (2*f+q) ≅
          fourierIntegralLevelDiagram (k := k) (r) ⋙ H C.j q) := by
  let : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  intro C
  exact absoluteFreeSpaceShift C f _ _ (2*f) (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,
    fourierIntegralLevelDiagram_annihilator (k := k) (P) z.unop⟩)
    (E.closedIncidence_topSheafTower h l D) (E.closedIncidence_integralDiagram_off h l D)

end DimensionGrowth.Endpoint
