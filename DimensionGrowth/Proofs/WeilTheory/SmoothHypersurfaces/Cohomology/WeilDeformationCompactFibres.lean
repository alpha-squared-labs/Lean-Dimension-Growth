/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseFibre
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilLisseParameterFibres

/-! Degreewise specialization on the actual smooth parameter open of
Deligne (8.10), for any finite coefficient ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology Stacks.Frobenius
open DimensionGrowth.PhasePair
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] hasSheafify_etaleModules_fourierKernel
variable (k : Type) [Field k] [Fintype k] (m d : ℕ)
local notation "O" => parameterOpen k m d
local notation "A" => Poly (CoeffRing k (m+1) (d+1)) (m+1)
local notation "π" => Spec.algebraMap (CoeffRing k (m+1) (d+1)) (A)
local notation "f" => Spec.algebraMap k (Poly k (m+1))
local notation "v" F:arg => coordinateSpec k (coefficients k (m+1) (d+1) F)
local notation "a" => specAlgebraMap k (Alg k)
local notation "good" F:arg => (v F) (IsLocalRing.closedPoint k) ∈ (O)

omit [Fintype k] in
/-- A rational coefficient point in the open, as a morphism of schemes. -/
def openParameter (F : Poly k (m+1)) (h : good F) : Spec (.of k) ⟶ (O).toScheme :=
  IsOpenImmersion.lift (O).ι (v F) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint k)])

omit [Fintype k] in
theorem openParameter_comp (F : Poly k (m+1)) (h : good F) :
    openParameter k m d F h ≫ (O).ι = v F := IsOpenImmersion.lift_fac ..

def geometricParameter (F : Poly k (m+1)) (h : good F) : GeometricPoint (O).toScheme where
  residueField := Alg k
  hom := (a) ≫ openParameter k m d F h

variable (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
  (x : GeometricPoint (Spec (.of (Poly (CoeffRing k (m+1) (d+1)) (m+1)))))
  (jc : CompactificationOf (Over.mk (Spec.algebraMap (CoeffRing k (m+1) (d+1)) (Poly (CoeffRing k (m+1) (d+1)) (m+1)))))
  (z : GeometricPoint (Spec (.of (Poly k (m+1))))) (jF : CompactificationOf (Over.mk (Spec.algebraMap k (Poly k (m+1)))))
local notation "G" i:arg => familyCompactImage k (m+1) (d+1) Λ ψ B x jc i

/-- The open restriction of the universal compact direct image, with its
original coefficient sheaf and cohomological degree. -/
abbrev openCompactImage (i : ℤ) := (etaleModuleInverseImage.{0,0} Λ (O).ι).obj (G i)

local notation "L" F:arg => phaseLevelSheaf Λ ψ B (schemeSizeBelow_spec_mvPolynomial k B (Fin (m+1))) z F
local notation "V" F:arg i:arg => (compactSupportSheafCohomology Λ (f) jF (Alg k) i).obj (L F)
local notation "GO" i:arg => openCompactImage k m d Λ ψ B x jc i

/-- The geometric fibre of the restricted direct image is the actual
compact cohomology of the polynomial, in each degree and at any precision. -/
def openCompactFibreIso (F : Poly k (m+1)) (deg : F.totalDegree ≤ d+1) (h : good F) (i : ℤ) :
    geometricSections Λ (geometricParameter k m d F h) (GO i) ≅ V F i := by
  have : LocallyOfFiniteType (f) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let t := openParameter k m d F h
  have fac : ((a) ≫ t) ≫ (O).ι = (a) ≫ (v F) := by rw [Category.assoc,openParameter_comp]
  let Γ := etaleModuleGlobalSections.{0,0} Λ (Spec (.of (Alg k)))
  let I := etaleModuleInverseImage.{0,0} Λ (a)
  let e := ((etaleModuleInverseImageCompIso Λ ((a) ≫ t) (O).ι).app (G i)).symm ≪≫
    eqToIso (congrArg (fun b ↦ (etaleModuleInverseImage.{0,0} Λ b).obj (G i)) fac) ≪≫
    (etaleModuleInverseImageCompIso Λ (a) (v F)).app (G i)
  exact Γ.mapIso (e ≪≫ I.mapIso (coefficientCompactImageIso k (m+1) (d+1) F Λ ψ B x z jc jF deg i)) ≪≫
    arithmeticCompactFibreIso Λ (f) jF (Alg k) (L F) i

/-- Local constancy on the discriminant open compares the two actual
geometric groups; their arithmetic Frobenius actions may differ. -/
def geometricComparisonOfLisse (F : Poly k (m+1)) (deg : F.totalDegree = d+1)
    (smooth : singularCone (atInfinity F) ⊆ {0}) (tame : ((d+1 : ℕ) : k) ≠ 0) (i : ℤ)
    (lisse : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ (O).toScheme.smallEtaleTopology (GO i)) :
    V F i ≅ V (fermatForm k (m+1) d) i := by
  let : IrreducibleSpace (O).toScheme := parameterOpen_irreducible k m d tame
  let : ConnectedSpace (O).toScheme := IrreducibleSpace.connectedSpace _
  have hF := (rational_mem_parameterOpen_iff k m d F deg).2 smooth
  have hD := fermat_mem_parameterOpen k m d tame
  exact (openCompactFibreIso k m d Λ ψ B x jc z jF F deg.le hF i).symm ≪≫
    lisseGeometricSectionsIso Λ (geometricParameter k m d F hF)
      (geometricParameter k m d _ hD) (GO i) lisse ≪≫
    openCompactFibreIso k m d Λ ψ B x jc z jF _ (fermatForm_homogeneous k (m+1) d).totalDegree_le hD i

end DimensionGrowth.WeilDeformation
