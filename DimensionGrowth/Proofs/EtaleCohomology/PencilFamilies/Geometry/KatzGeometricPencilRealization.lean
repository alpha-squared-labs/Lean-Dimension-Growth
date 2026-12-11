/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzQuadricCubicFibres
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperStalkFiniteDimension
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzClosedFibreRestriction
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzFlatPencilBinaryRange
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange

/-! The specialization field of the étale signature on homogeneous quadrics and cubics.
Its geometric input is the finite-coefficient specialization of the same relative Proj. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
namespace DimensionGrowth
open EtaleSpecialization EtaleNearbyCycles Katz.ProjectivePencil

/-- The common étale datum uses the matrix of the original proper pencil on every
homogeneous quadric and cubic, for every parameter and every degree. -/
theorem referenceEtale_geometricPencilSpecialization {k : Type} [Field k] [Fintype k] {M : ℕ}
    {q f : Poly k (M+1)} (v : Vec k M) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3)
    (t : Alg k) (i : ℕ) :
    referenceEtale.specialization q f v t i =
      (quadricCubic q f v hq hf).geometricStalkSpecialization t i :=
  geometricPencilSpecialization_eq referenceEtaleSeed v hq hf t i

namespace Katz.ProjectivePencil
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] traitResidueClosed traitHenselian

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {M r : ℕ} (F : ProjectivePencil k M r) (t : Ω)
local notation "Xₜ" => pullback F.projection (trait (k := k) t)
local notation "g" => pullback.snd F.projection (trait (k := k) t)
local notation "j" => pullback.snd (traitGenericParameter (Ω := Ω)).hom (g)

/-- The finite geometric specialization maps on the completed pencil with its original
constant coefficient tower, including the transitions used to form the adic stalk. -/
@[expose] def completedSpecialization (n : ℕᵒᵖ) (i : ℕ) :=
  globalSpecialization (j) (traitSpecialMember F.projection t)
    ((constantSheaf (Xₜ).smallEtaleTopology (ModuleCat.{0} ℤ_[2])).obj ((coefficientTower 2).obj n))
    (i : ℤ)

/-- Proper base change, finite generation and passage to the inverse limit carry the range
on the finite-coefficient completed pencil to the matrices of its actual rational stalks. -/
theorem geometricStalkSpecialization_range_of_completed (b : ℕ)
    (critical : ∀ n, Function.Surjective (F.completedSpecialization t n b))
    (above : ∀ n i, b < i → Function.Bijective (F.completedSpecialization t n i)) :
    ∀ i, b ≤ i → Function.Surjective (F.geometricStalkSpecialization t i).map ∧
      (b < i → Function.Bijective (F.geometricStalkSpecialization t i).map) := by
  have : IsProper (g) := MorphismProperty.pullback_snd _ _ inferInstance
  have finite := EtaleBaseChange.finite_stalkTower_of_stacks0GLH F.projection
    (EtaleCompactSections.HenselianPoint.localClosedPoint _ ≫ trait (k := k) t) 2
    (Marmon.proper_torsionBaseChange _) (EtaleBaseChange.compactFinitenessBoundedBelow_proved _) b
  obtain ⟨crit, high⟩ := rationalSpecializationAt_range_of_trait F.projection t 2
    (Marmon.proper_torsionBaseChange _) (Marmon.proper_torsionBaseChange _) b finite critical above
  intro i hi
  rcases hi.eq_or_lt with rfl | lt
  · exact ⟨(F.geometricStalkSpecialization_range_iff t b).1.mpr crit, fun h ↦ (lt_irrefl _ h).elim⟩
  · have bij := (ConcreteCategory.isIso_iff_bijective _).mp (high i lt)
    exact ⟨(F.geometricStalkSpecialization_range_iff t i).1.mpr bij.2,
      fun _ ↦ (F.geometricStalkSpecialization_range_iff t i).2.mpr bij⟩

section MemberGeometry
variable {K : Type} [Field K] {m r' : ℕ} (P : ProjectivePencil K m r') (z : Alg K)
local notation "closedFibre" => (pullback P.projection (pencilFieldParameter (k := K) z) : Scheme.{0})
local notation "genericFibre" => (pullback (traitGenericParameter (Ω := Alg K)).hom
  (pullback.snd P.projection (trait (k := K) z)) : Scheme.{0})

/-- The three scheme-theoretic hypotheses used in SGA 7 for the given pencil member. -/
@[expose] def memberGeometry (n d : ℕ) : Prop :=
  Flat P.projection ∧ topologicalKrullDim genericFibre ≤ n ∧
    topologicalKrullDim (singularLocus closedFibre) ≤ d

/-- For the actual relative Proj, a flat projection and the dimensions of the geometric
generic fibre and singular locus of this special fibre imply the rational matrix range. -/
theorem geometricStalkSpecialization_range_of_memberGeometry
    {p : ℕ} [Fact p.Prime] [CharP K p] (odd : p ≠ 2) (n d : ℕ) (hd : d ≤ n)
    (h : P.memberGeometry z n d) :
    ∀ i, n+d+1 ≤ i → Function.Surjective (P.geometricStalkSpecialization z i).map ∧
      (n+d+1 < i → Function.Bijective (P.geometricStalkSpecialization z i).map) := by
  have : Flat P.projection := h.1
  have range := fun a ↦ flatPencil_binary_specialization P.projection z odd a n d hd h.2.2 h.2.1
  apply P.geometricStalkSpecialization_range_of_completed
  · intro a
    have eq : ((n+d+1 : ℕ) : ℤ) = (n:ℤ)+d+1 := by omega
    unfold completedSpecialization
    rw [eq]
    exact (range a.unop).1
  · intro a i hi
    exact (range a.unop).2 (i : ℤ) (by omega)

end MemberGeometry

/-- The scheme-theoretic specialization hypotheses for the quadric–cubic pencil.
The threshold is uniform in the equations. -/
@[expose] def QuadricCubicSpecializationGeometry (M p₀ : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (q f : Poly k (M+1)) (v : Vec k M) (a : ℕ)
      (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3), v ≠ 0 → a ≤ 1 →
    let Q := geometric q
    let H := geometric f
    let z₀ := MvPolynomial.X (Fin.last M)
    let V := MvPolynomial.rename (Fin.castAdd 1) (geometric (linForm v))
    affineDim {x | MvPolynomial.eval x Q = 0 ∧ MvPolynomial.eval x H = 0} = ↑(M-1) →
    affineDim (homogeneousSection Q H z₀) = ↑(M-2) →
    (∀ t : Alg k, let L := V - MvPolynomial.C t*z₀
      affineDim (homogeneousSection Q H L) = ↑(M-2) ∧ dimAtMost (singularCI ![Q,H,L]) (a+1)) →
    ∀ t : Alg k, (quadricCubic q f v hq hf).memberGeometry t (M-3) a

/-- Katz's affine cone assumptions imply all three geometric conditions for
SGA 7 on the displayed relative Proj in every characteristic. -/
theorem quadricCubicSpecializationGeometry {M : ℕ} (width : 3 ≤ M) :
    QuadricCubicSpecializationGeometry M 0 := by
  intro k _ _ _ q f v a hq hf _ _ Q H z₀ V pair _ members t
  have cuts := fun z ↦ (members z).1.le
  exact ⟨quadricCubic_projection_flat q f v hq hf width pair cuts,
    quadricCubic_traitGeneric_dimension q f v hq hf width cuts t,
    quadricCubic_specialSingular_dimension q f v hq hf t a (members t).2⟩

/-- The third KATZ assertion on the shared rational stalk matrices. The cutoff
2 works uniformly in the field, both equations, the direction, and the member. -/
theorem quadricCubic_specialization_range (E : EtaleData) {k : Type} [Field k] [Fintype k]
    (odd : 2 < ringChar k) {M : ℕ} (width : 3 ≤ M) (q f : Poly k (M+1)) (v : Vec k M)
    (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3) (a : ℕ) (ha : a ≤ M-3)
    (pair : affineDim {x | MvPolynomial.eval x (geometric q) = 0 ∧ MvPolynomial.eval x (geometric f) = 0} = ↑(M-1))
    (members : ∀ z : Alg k,
      let L := MvPolynomial.rename (Fin.castAdd 1) (geometric (linForm v)) -
        MvPolynomial.C z * MvPolynomial.X (Fin.last M)
      affineDim (homogeneousSection (geometric q) (geometric f) L) ≤ ↑(M-2) ∧
        dimAtMost (singularCI ![geometric q,geometric f,L]) (a+1))
    (z : Alg k) (i : ℕ) (hi : M-2+a ≤ i) :
    Function.Surjective (E.withGeometricPencilSpecialization.specialization q f v z i).map ∧
      (M-2+a < i → Function.Bijective (E.withGeometricPencilSpecialization.specialization q f v z i).map) := by
  rw [geometricPencilSpecialization_eq E v hq hf]
  let P := quadricCubic q f v hq hf
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have geom : P.memberGeometry z (M-3) a :=
    ⟨quadricCubic_projection_flat q f v hq hf width pair (fun t ↦ (members t).1),
      quadricCubic_traitGeneric_dimension q f v hq hf width (fun t ↦ (members t).1) z,
      quadricCubic_specialSingular_dimension q f v hq hf z a (members z).2⟩
  have range := P.geometricStalkSpecialization_range_of_memberGeometry z odd.ne' (M-3) a ha geom
  rw [show M-3+a+1 = M-2+a by omega] at range
  exact range i hi

end Katz.ProjectivePencil
end DimensionGrowth
