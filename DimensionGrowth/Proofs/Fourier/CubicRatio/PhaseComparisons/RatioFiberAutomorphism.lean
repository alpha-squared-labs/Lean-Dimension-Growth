/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.CategoryTheory.Galois.Homomorphism
public import Mathlib.RingTheory.Etale.Finite

/-! Automorphisms of the geometric fibre of actual finite étale algebras. -/

public noncomputable section
open CategoryTheory CategoryTheory.PreGaloisCategory CommAlgCat
namespace DimensionGrowth

universe u v w

/-- The forward direction of SGA 1, Exposé V, Proposition 6.9 for Galois categories. -/
theorem ratioFiber_surjective_of_preservesConnected
    {C D : Type*} [Category* C] [Category* D] [GaloisCategory C] [GaloisCategory D]
    (P : D ⥤ C) (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] [FiberFunctor (P ⋙ F)]
    (hc : PreservesIsConnected P) :
    Function.Surjective (((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F) :=
  (mapAut_whiskeringLeft_surjective_iff P F).mpr hc

variable (R S Ω : Type u) [CommRing R] [CommRing S] [Field Ω]
  [Algebra R S] [Algebra R Ω] [Algebra S Ω] [IsScalarTower R S Ω]

/-- The map on fibre automorphism groups of finite étale affine covers induced by `R → S`
at a compatible geometric point. -/
def finiteEtale_fiberMap : Aut (FiniteEtale.fiber.{u} S Ω) →* Aut (FiniteEtale.fiber.{u} R Ω) :=
  (FiniteEtale.fiberIsoBaseChangeFiber R Ω S).symm.conjAut.toMonoidHom.comp
    (((Functor.whiskeringLeft _ _ _).obj (FiniteEtale.baseChange.{u} R S).op).mapAut _)

/-- The base-change map is continuous for the usual profinite fibre automorphism topologies. -/
theorem finiteEtale_fiberMap_continuous : Continuous (finiteEtale_fiberMap R S Ω) := by
  exact (FiniteEtale.fiberIsoBaseChangeFiber R Ω S).symm.continuous_conjAut.comp
    (continuous_mapAut_whiskeringLeft _ _)

open scoped TensorProduct

/-- A finite list of pointed finite étale algebras is dominated by a single pointed algebra. -/
private theorem jointPoint (s : Finset (Σ A : (FiniteEtale.{u} R)ᵒᵖ, (FiniteEtale.fiber R Ω).obj A)) :
    ∃ (B : (FiniteEtale.{u} R)ᵒᵖ) (b : (FiniteEtale.fiber R Ω).obj B),
      ∀ a ∈ s, ∃ f : B ⟶ a.1, (FiniteEtale.fiber R Ω).map f b = a.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.op (FiniteEtale.of R R), Algebra.ofId R Ω, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨B, b, hb⟩ := ih
    let T := a.1.unop ⊗[R] B.unop
    have : Module.Finite R T := Module.Finite.trans a.1.unop T
    have : Algebra.Etale R T := Algebra.Etale.comp R a.1.unop T
    let t : T →ₐ[R] Ω := Algebra.TensorProduct.lift a.2 b (fun _ _ ↦ .all _ _)
    let l : a.1.unop ⟶ FiniteEtale.of R T := FiniteEtale.ofHom Algebra.TensorProduct.includeLeft
    let r : B.unop ⟶ FiniteEtale.of R T := FiniteEtale.ofHom Algebra.TensorProduct.includeRight
    refine ⟨.op (FiniteEtale.of R T), t, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine ⟨l.op, AlgHom.ext fun x ↦ ?_⟩
      let b' : B.unop →ₐ[R] Ω := b
      let j' : j.1.unop →ₐ[R] Ω := j.2
      change j' x * b' 1 = j' x
      rw [map_one, mul_one]
    · obtain ⟨f, hf⟩ := hb j hj
      refine ⟨r.op ≫ f, ?_⟩
      change (t.comp Algebra.TensorProduct.includeRight).comp f.unop.hom.hom = j.2
      have hr : t.comp Algebra.TensorProduct.includeRight = b := by
        ext x
        let a' : a.1.unop →ₐ[R] Ω := a.2
        let b' : B.unop →ₐ[R] Ω := b
        change a' 1 * b' x = b' x
        rw [map_one, one_mul]
      rw [hr]
      exact hf

/-- Matching one point of each finite étale algebra suffices for surjectivity on the entire
fibre automorphism group. Tensor products match finite sets of points simultaneously, and
compactness of the source automorphism group matches all of them. -/
theorem finiteEtale_fiberMap_surjective_of_pointwise
    (points : ∀ (τ : Aut (FiniteEtale.fiber.{u} R Ω)) (A : (FiniteEtale.{u} R)ᵒᵖ)
      (x : (FiniteEtale.fiber R Ω).obj A), ∃ σ : Aut (FiniteEtale.fiber.{u} S Ω),
      (finiteEtale_fiberMap R S Ω σ).asIso.hom.app A x = τ.asIso.hom.app A x) :
    Function.Surjective (finiteEtale_fiberMap R S Ω) := by
  intro τ
  let F := FiniteEtale.fiber.{u} S Ω
  let E := FiniteEtale.fiber.{u} R Ω
  let P := (FiniteEtale.baseChange.{u} R S).op
  let e := FiniteEtale.fiberIsoBaseChangeFiber R Ω S
  let cl (a : Σ A, E.obj A) : Set (Aut F) :=
    {σ | (finiteEtale_fiberMap R S Ω σ).asIso.hom.app a.1 a.2 = τ.asIso.hom.app a.1 a.2}
  have hcl (a : Σ A, E.obj A) : IsClosed (cl a) := by
    let y : F.obj (P.obj a.1) := e.hom.app a.1 a.2
    have h : Continuous (fun σ : Aut F ↦ σ • y) :=
      continuous_id.smul continuous_const
    have hi : Continuous (e.inv.app a.1 : F.obj (P.obj a.1) → E.obj a.1) :=
      continuous_of_discreteTopology
    exact isClosed_eq (hi.comp h) continuous_const
  have hn : (⋂ a, cl a).Nonempty := by
    rw [← Set.univ_inter (⋂ a, cl a)]
    apply CompactSpace.isCompact_univ.inter_iInter_nonempty cl hcl
    intro s
    obtain ⟨B,b,hb⟩ := jointPoint R Ω s
    obtain ⟨σ,hσ⟩ := points τ B b
    refine ⟨σ, Set.mem_univ _, ?_⟩
    simp only [Set.mem_iInter]
    intro a ha
    obtain ⟨f,hf⟩ := hb a ha
    change (finiteEtale_fiberMap R S Ω σ).asIso.hom.app a.1 a.2 = τ.asIso.hom.app a.1 a.2
    rw [← hf, NatTrans.naturality_apply, NatTrans.naturality_apply, hσ]
  obtain ⟨σ,hσ⟩ := hn
  exact ⟨σ, by ext A x; exact Set.mem_iInter.mp hσ ⟨A,x⟩⟩

/-- Postcomposition by an automorphism of the field of values acts on all finite étale fibres. -/
def finiteEtale_fiberPostcomp (g : Ω ≃ₐ[S] Ω) : Aut (FiniteEtale.fiber.{u} S Ω) :=
  Aut.of <| NatIso.ofComponents
    (fun A ↦ FintypeCat.equivEquivIso
      { toFun := fun x : A.unop →ₐ[S] Ω ↦ g.toAlgHom.comp x
        invFun := fun x : A.unop →ₐ[S] Ω ↦ g.symm.toAlgHom.comp x
        left_inv := fun (x : A.unop →ₐ[S] Ω) ↦ AlgHom.ext fun z ↦ g.symm_apply_apply (x z)
        right_inv := fun (x : A.unop →ₐ[S] Ω) ↦ AlgHom.ext fun z ↦ g.apply_symm_apply (x z) })
    (fun f ↦ by ext x; rfl)

theorem finiteEtale_fiberPostcomp_apply (g : Ω ≃ₐ[S] Ω) (A : (FiniteEtale.{u} S)ᵒᵖ)
    (x : A.unop →ₐ[S] Ω) :
    (finiteEtale_fiberPostcomp S Ω g).asIso.hom.app A x = g.toAlgHom.comp x := by
  apply AlgHom.ext
  intro y
  rfl

/-- On the base fibre the same field automorphism acts by restriction of scalars. -/
theorem finiteEtale_fiberMap_postcomp (g : Ω ≃ₐ[S] Ω) (A : (FiniteEtale.{u} R)ᵒᵖ)
    (x : A.unop →ₐ[R] Ω) :
    (finiteEtale_fiberMap R S Ω (finiteEtale_fiberPostcomp S Ω g)).asIso.hom.app A x =
      (g.toAlgHom.restrictScalars R).comp x := by
  apply AlgHom.ext
  intro z
  change g ((Algebra.TensorProduct.liftEquivRight R S A.unop Ω x) (1 ⊗ₜ[R] z)) = g (x z)
  change g (algebraMap S Ω 1 * x z) = _
  rw [map_one, one_mul]

end DimensionGrowth
