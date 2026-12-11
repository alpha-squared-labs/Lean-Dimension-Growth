/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedRiemannHurwitz
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameGaloisKernel

/-! The tame geometric monodromy of the affine or projective line is
trivial when its order is prime to the characteristic. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections.ParameterProjectiveLine CurveRamification
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}} [irr : IrreducibleSpace U]
    (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
local instance : ConnectedSpace U := @IrreducibleSpace.connectedSpace U _ irr

/-- The ramification indices of the smooth compactification are prime
to the residue characteristic if the degree of the Galois cover is. -/
theorem CoverCompactification.tame_of_primeToFibre (B : FiniteEtaleOver U)
    [PreGaloisCategory.IsGalois B] (v : GeometricPoint U) (y : (finiteEtaleFiberFunctor v).obj B)
    (C : CoverCompactification K (projToSpecCoeff K 1) j B.hom)
    (prime : ¬ringChar K ∣ Nat.card ((finiteEtaleFiberFunctor v).obj B))
    (x : C.Vb) (hx : x ∉ Set.range C.j) :
    ¬ ringChar ((binaryProjectiveLine K).residueField (C.fb x)) ∣ index C.fb x := by
  have conn : ConnectedSpace B.left := connectedSpace_left_of_isConnected B inferInstance
  have : ConnectedSpace ((𝟭 Scheme).obj B.left) := conn
  have dvd := CoverCompactification.index_dvd_degree_of_galois j B C v y x hx
  change index C.fb x ∣ CoverCompactification.coverDegree j B.hom C at dvd
  rw [CoverCompactification.coverDegree_eq_fiberCard j B C v] at dvd
  let z := C.fb x
  let : Algebra K ((binaryProjectiveLine K).residueField z) := ((Scheme.ΓSpecIso (.of K)).inv ≫
    (projToSpecCoeff K 1).appTop ≫ (binaryProjectiveLine K).Γevaluation z).hom.toAlgebra
  have hc := Algebra.ringChar_eq K ((binaryProjectiveLine K).residueField z)
  exact fun h ↦ prime (hc ▸ dvd_trans h dvd)

variable {S M : Type} [Field S] [Finite S] [CharP S 2] [AddCommGroup M] [Module S M]
    [FiniteDimensional S M] {ρ : Representation S (GeometricGroup K) M}

/-- There is no nontrivial prime-to-characteristic geometric representation
on a projective line with at most one missing point. -/
theorem GenericCurveLocalSystem.trivial_of_atMostOne_primeToChar (A : GenericCurveLocalSystem K j ρ)
    [Finite (punctures K j)] (few : Nat.card (punctures K j) ≤ 1) (prime : ¬ringChar K ∣ ρ.ker.index)
    (g : GeometricGroup K) : ρ g = 1 := by
  classical
  let v := curveGeometricGenericPoint K j
  obtain ⟨B,y,gal,deg,_⟩ := A.exists_kernelCover
  have conn : ConnectedSpace B.left := connectedSpace_left_of_isConnected B inferInstance
  have : ConnectedSpace ((𝟭 Scheme).obj B.left) := conn
  obtain ⟨C⟩ := nonempty_puncturedLine_coverCompactification j B
  have tame := CoverCompactification.tame_of_primeToFibre j B v y C (deg ▸ prime)
  have bound := CoverCompactification.degree_le_one_of_atMostOne_tame j B.hom C few tame
  rw [CoverCompactification.coverDegree_eq_fiberCard j B C v,deg] at bound
  have pos : 0 < Nat.card ((finiteEtaleFiberFunctor v).obj B) := @Nat.card_pos _ ⟨y⟩ inferInstance
  rw [deg] at pos
  have eq : ρ.ker = ⊤ := Subgroup.index_eq_one.mp (by omega)
  exact show g ∈ ρ.ker from eq ▸ Subgroup.mem_top g

end DimensionGrowth.Fourier
