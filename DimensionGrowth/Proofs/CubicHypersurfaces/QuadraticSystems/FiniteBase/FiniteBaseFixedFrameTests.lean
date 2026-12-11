/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNormalFormNormalization
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.FiniteProjectiveBaseSpecialization
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! A single constructible coefficient test for the given rational
normal frame. It keeps the matrix, all six output polynomials and the
residual, as well as the equation on the original variables. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

variable {R : Type} [CommRing R] {n : ℕ}

def finiteBaseSixNormalAt (Q : Fin 6 → Poly R 4) (G : Poly R 4) {k : Type} [Field k] (φ : R →+* k) : Prop :=
  ∃ M : NormalForms k 4 6, (∀ i,M.outputs i=map φ (Q i)) ∧ M.residual=map φ G ∧ M.base.Finite ∧ M.genericallyFinite

def finiteBaseSixFrameAt (F : Poly R n) (A : Matrix (Fin (6+4)) (Fin n) R) (Q : Fin 6 → Poly R 4)
    (G : Poly R 4) {k : Type} [Field k] (φ : R →+* k) : Prop :=
  Function.Surjective (A.map φ).mulVecLin ∧
    map φ F=normalFramePolynomial (A.map φ) (fun i ↦ map φ (Q i)) (map φ G) ∧
    LinearIndependent k (fun i ↦ map φ (Q i)) ∧ finiteBaseSixNormalAt Q G ((algebraMap k (Alg k)).comp φ)

private theorem geometricOutput_descends {k : Type} [Field k] (Q : Fin 6 → Poly k 4)
    (ind : LinearIndependent (Alg k) (fun i ↦ geometric (Q i))) : LinearIndependent k Q := by
  let φ := algebraMap k (Alg k)
  rw [Fintype.linearIndependent_iff] at ind ⊢
  intro c zer i
  apply φ.injective
  rw [map_zero]
  apply ind (fun i ↦ φ (c i)) _ i
  simpa only [smul_eq_C_mul,map_sum,map_mul,map_C,geometric,map_zero,φ] using congrArg (map φ) zer

/-- In an algebraically closed field the finite-base predicate for the
specified outputs and residual is constant on finitely many coefficient
zero patterns, uniformly in the two fields. -/
theorem finiteBaseSixNormalAt_tests (Q : Fin 6 → Poly R 4) (G : Poly R 4)
    (hq : ∀ i,(Q i).IsHomogeneous 2) (hg : G.IsHomogeneous 3) :
    ∃ U : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈U,φ a=0 ↔ ψ a=0) →
        (finiteBaseSixNormalAt Q G φ ↔ finiteBaseSixNormalAt Q G ψ) := by
  obtain ⟨I,independent⟩ := polynomialIndependence_reductionTests Q
  obtain ⟨Z,finite⟩ := finiteProjectiveBase_reductionTests Q
  obtain ⟨J,generic⟩ := genericallyFiniteOutput_reductionTests Q
  let U := (I∪Z)∪J
  have transfer (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l] (φ : R →+* k) (ψ : R →+* l)
      (same : ∀ a∈U,φ a=0 ↔ ψ a=0) (hold : finiteBaseSixNormalAt Q G φ) : finiteBaseSixNormalAt Q G ψ := by
    obtain ⟨M,oldQ,_,base,gen⟩ := hold
    have ind := (independent k l φ ψ (fun a ha ↦ same a (by simp [U,ha]))).mp ((funext oldQ) ▸ M.independent)
    let N : NormalForms l 4 6 := ⟨fun i ↦ map ψ (Q i),fun i ↦ (hq i).map ψ,ind,map ψ G,hg.map ψ⟩
    exact ⟨N,fun _ ↦ rfl,rfl,finite k l φ ψ (fun a ha ↦ same a (by simp [U,ha])) M N oldQ (fun _ ↦ rfl) base,
      generic k l φ ψ (fun a ha ↦ same a (by simp [U,ha])) M N oldQ (fun _ ↦ rfl) gen⟩
  exact ⟨U,fun k l _ _ _ _ φ ψ same ↦ ⟨transfer k l φ ψ same,transfer l k ψ φ (fun a ha ↦ (same a ha).symm)⟩⟩

/-- In an algebraically closed parameter field the finite base and the
generic fibre may be read in that very field as used in chart uniqueness. -/
theorem finiteBaseSixFrameAt_algebraicallyClosed (F : Poly R n) (A : Matrix (Fin (6+4)) (Fin n) R)
    (Q : Fin 6 → Poly R 4) (G : Poly R 4) (hq : ∀ i,(Q i).IsHomogeneous 2) (hg : G.IsHomogeneous 3)
    {k : Type} [Field k] [IsAlgClosed k] (φ : R →+* k) :
    finiteBaseSixFrameAt F A Q G φ ↔ Function.Surjective (A.map φ).mulVecLin ∧
      map φ F=normalFramePolynomial (A.map φ) (fun i ↦ map φ (Q i)) (map φ G) ∧
      LinearIndependent k (fun i ↦ map φ (Q i)) ∧ finiteBaseSixNormalAt Q G φ := by
  obtain ⟨U,test⟩ := finiteBaseSixNormalAt_tests Q G hq hg
  have same := test (Alg k) k ((algebraMap k (Alg k)).comp φ) φ (fun a _ ↦ map_eq_zero_iff _ (algebraMap k (Alg k)).injective)
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ same

/-- Tests on the data of one fixed frame. Agreement of the zero pattern
keeps this exact specialized matrix and these exact polynomials in the
new ground field, including its polynomial equation. -/
theorem finiteBaseSix_fixedFrameTests (F : Poly R n) (A : Matrix (Fin (6+4)) (Fin n) R)
    (Q : Fin 6 → Poly R 4) (G : Poly R 4) (hq : ∀ i,(Q i).IsHomogeneous 2) (hg : G.IsHomogeneous 3) :
    ∃ U : Finset R, ∀ (k l : Type) [Field k] [Field l] (φ : R →+* k) (ψ : R →+* l),
      (∀ a∈U,φ a=0 ↔ ψ a=0) → (finiteBaseSixFrameAt F A Q G φ ↔ finiteBaseSixFrameAt F A Q G ψ) := by
  obtain ⟨J,rank⟩ := determinantFrame_rankTests A (6+4)
  obtain ⟨V,gtest⟩ := finiteBaseSixNormalAt_tests Q G hq hg
  let D := normalFramePolynomial A Q G-F
  let U := (J∪V)∪D.support.image D.coeff
  have transfer (k l : Type) [Field k] [Field l] (φ : R →+* k) (ψ : R →+* l)
      (same : ∀ a∈U,φ a=0 ↔ ψ a=0) (old : finiteBaseSixFrameAt F A Q G φ) : finiteBaseSixFrameAt F A Q G ψ := by
    obtain ⟨onto,eq,_,geom⟩ := old
    let ι := algebraMap k (Alg k)
    let μ := algebraMap l (Alg l)
    have sameGeom (a) (ha : a∈V) : (ι.comp φ) a=0 ↔ (μ.comp ψ) a=0 := by
      simp only [RingHom.comp_apply,map_eq_zero_iff _ ι.injective,map_eq_zero_iff _ μ.injective]
      exact same a (by simp [U,ha])
    have model := (gtest (Alg k) (Alg l) (ι.comp φ) (μ.comp ψ) sameGeom).mp geom
    have r : (A.map φ).rank=6+4 := by simpa only [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp onto
    have r' := (rank k l φ ψ (fun a ha ↦ same a (by simp [U,ha]))).mp r
    have van : map φ D=0 := by rw [show D=_ from rfl,map_sub,normalFramePolynomial_map,eq,sub_self]
    have newD := coefficientTests D φ ψ (fun a h ↦ same a (by simp [U,h])) van
    rw [show D=_ from rfl,map_sub,normalFramePolynomial_map,sub_eq_zero] at newD
    have ind : LinearIndependent l (fun i ↦ map ψ (Q i)) := by
      obtain ⟨M,out,_⟩ := model
      apply geometricOutput_descends
      have out' (i) : M.outputs i=geometric (map ψ (Q i)) := (out i).trans (MvPolynomial.map_map ..).symm
      exact (funext out') ▸ M.independent
    exact ⟨Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa only [Fintype.card_fin] using r'),newD.symm,ind,model⟩
  exact ⟨U,fun k l _ _ φ ψ same ↦ ⟨transfer k l φ ψ same,transfer l k ψ φ (fun a ha ↦ (same a ha).symm)⟩⟩

theorem finiteBaseSixFrameAt_residue {F : Poly R n} {A : Matrix (Fin (6+4)) (Fin n) R}
    {Q : Fin 6 → Poly R 4} {G : Poly R 4} (hq : ∀ i,(Q i).IsHomogeneous 2) (hg : G.IsHomogeneous 3)
    {k : Type} [Field k] {φ : R →+* k} (data : finiteBaseSixFrameAt F A Q G φ) :
    finiteBaseSixResidueFrame (map φ F) := by
  obtain ⟨onto,equation,ind,M,outputs,_,base,gen⟩ := data
  let H : NormalForms k 4 6 := ⟨fun i ↦ map φ (Q i),fun i ↦ (hq i).map φ,ind,map φ G,hg.map φ⟩
  exact ⟨A.map φ,H,M,onto,equation,fun i ↦ (outputs i).trans (MvPolynomial.map_map ..).symm,base,gen⟩

end DimensionGrowth
