/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.ParameterProductCurveComponents
public import TauCeti.AlgebraicGeometry.Sites.Etale.DisjointCover
public import Mathlib.Algebra.Category.ModuleCat.Products

/-! Restriction to the geometric components of the pencil's product cover,
and the constant-coefficient sections which distinguish these components. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections.IntegralEtaleComponentFamily
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} (V : S.Etale) (F : IntegralEtaleComponentFamily V.hom)

/-- One component viewed as an object of the original small étale site. -/
def sitePiece (i : F.ι) : S.Etale :=
  letI := F.etale i
  Scheme.Etale.mk ((F.opens i).ι ≫ V.hom)

/-- The map from one component into the original étale object. -/
def siteInclusion (i : F.ι) : F.sitePiece V i ⟶ V :=
  MorphismProperty.Over.homMk (F.opens i).ι rfl

theorem site_cover : ⋃ i, Set.range (F.siteInclusion V i).left = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ ⨆ i, F.opens i := F.cover ▸ Opens.mem_top x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  exact Set.mem_iUnion.mpr ⟨i,⟨⟨x,hi⟩,rfl⟩⟩

theorem site_disjoint : Pairwise (fun i j ↦
    Disjoint (Set.range (F.siteInclusion V i).left) (Set.range (F.siteInclusion V j).left)) := by
  intro i j ne
  change Disjoint (Set.range (F.opens i).ι) (Set.range (F.opens j).ι)
  simpa only [Scheme.Opens.range_ι] using Opens.coe_disjoint.mpr (F.disjoint ne)

variable {R : Type} [Ring R] (G : Sheaf S.smallEtaleTopology (ModuleCat.{0} R))

/-- Sections of any étale module sheaf on the whole cover split as the
product of sections on its open and closed components. -/
def sectionsEquiv : G.obj.obj (op V) ≃ₗ[R] (∀ i, G.obj.obj (op (F.sitePiece V i))) := by
  have mono (i : F.ι) : Mono (F.siteInclusion V i).left := inferInstanceAs (Mono (F.opens i).ι)
  let lim := Scheme.Etale.isLimitSectionsDisjointCover (F.siteInclusion V) (site_cover V F) (site_disjoint V F) G
  exact (lim.conePointUniqueUpToIso (ModuleCat.productConeIsLimit _)).toLinearEquiv

/-- The ith coordinate of the section product is the actual restriction map. -/
theorem sectionsEquiv_apply (s : G.obj.obj (op V)) (i : F.ι) :
    F.sectionsEquiv V G s i = G.obj.map (F.siteInclusion V i).op s := by
  have mono (j : F.ι) : Mono (F.siteInclusion V j).left := inferInstanceAs (Mono (F.opens j).ι)
  let lim := Scheme.Etale.isLimitSectionsDisjointCover (F.siteInclusion V) (site_cover V F) (site_disjoint V F) G
  exact congrArg (fun g ↦ g s) (lim.conePointUniqueUpToIso_hom_comp (ModuleCat.productConeIsLimit _) (Discrete.mk i))

variable (M : ModuleCat.{0} R)
local notation "L" => (constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj M

/-- Extend a vector on one component by zero on all the other components. -/
def componentSection (i : F.ι) (v : M) : (L).obj.obj (op V) := by
  classical
  exact (F.sectionsEquiv V L).symm (fun j ↦ if j = i then
    ((toSheafify S.smallEtaleTopology ((Functor.const _).obj M)).app (op (F.sitePiece V j))) v else 0)

/-- Restricting the component section is the given vector on its chosen
component and zero elsewhere. -/
theorem componentSection_restrict (i j : F.ι) (v : M) [Decidable (j = i)] :
    (L).obj.map (F.siteInclusion V j).op (F.componentSection V M i v) =
      if j = i then ((toSheafify S.smallEtaleTopology ((Functor.const _).obj M)).app (op (F.sitePiece V j))) v else 0 := by
  rw [← F.sectionsEquiv_apply V L,componentSection,LinearEquiv.apply_symm_apply]
  congr

end DimensionGrowth.EtaleCompactSections.IntegralEtaleComponentFamily

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "U" => parameterOpen (fixedSquareDiscriminant (inc m) (inc d) (inc e))
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k

/-- The characteristic section of a geometric component of the actual product
cover, with values in the regular coefficient module. -/
def modTwoProductComponentSection (R : Type) [_root_.Ring R] (i : (modTwoProductCurveComponents m d e).ι) :
    ((constantSheaf (U).smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj.obj (op Y) :=
  (modTwoProductCurveComponents m d e).componentSection Y (ModuleCat.of R R) i (1 : R)

end DimensionGrowth.FixedSquareEllipticOpen
