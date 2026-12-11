/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteMonodromyTest
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationMap
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCoverComparison
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategoryTransitivity

/-! One connected finite étale cover detects all the absolutely irreducible
factors simultaneously under pullback, including change of geometric base point. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable {X : Scheme.{0}} [ConnectedSpace X] (x : GeometricPoint X)
local notation "Γ" => EtaleFundamentalGroup X x
local notation "pull" g:arg y:arg P:arg => (etaleFundamentalGroupMulEquiv (P)).toMonoidHom.comp
  (etaleFundamentalGroupMap (g) (y)).toMonoidHom

/-- The connected finite étale cover belonging to an open normal subgroup.
Whenever its pullback is connected, the map of fundamental groups
surjects onto the corresponding finite quotient. -/
theorem exists_cover_detecting_finiteQuotient (N : OpenNormalSubgroup (Γ)) :
    ∃ Y : FiniteEtaleOver X, ConnectedSpace Y.left ∧
      ∀ {C : Scheme.{0}} [ConnectedSpace C] (g : C ⟶ X) (y : GeometricPoint C)
        (P : finiteEtaleFiberFunctor (y.map g) ≅ finiteEtaleFiberFunctor x),
        ConnectedSpace ((finiteEtaleBaseChange g).obj Y).left →
        Function.Surjective ((QuotientGroup.mk' N.toSubgroup).comp (pull g y P)) := by
  classical
  obtain ⟨Y,e,he⟩ := exists_quotientCover (x:=x) (V:=N.toSubgroup) N.toOpenSubgroup.isOpen
  refine ⟨Y,connectedSpace_of_quotient_equiv Y e he,fun {C} _ g y P connected q ↦ ?_⟩
  let Z := (finiteEtaleBaseChange g).obj Y
  let q₁ := finiteEtaleFiberProjectionEquiv g y Y
  let q₂ := (asIso (P.hom.app Y)).toEquiv
  let coord := (q₁.trans q₂).trans e
  let u := coord.symm (1 : Γ ⧸ N.toSubgroup)
  let v := coord.symm q
  have : PreGaloisCategory.IsConnected Z := isConnected_of_connectedSpace_left Z
  obtain ⟨a,h⟩ := Stacks.FundamentalGroup.exists_aut_app_eq_of_isConnected (finiteEtaleFiberFunctor y) Z u v
  have trans (w : finiteEtaleFiber y Z) :
      coord (((a.asIso.app Z).hom) w) = ((pull g y P) a) • coord w := by
    change e (P.hom.app Y (finiteEtaleFiberProjection g y Y ((a.asIso.app Z).hom w))) = _
    rw [etaleFundamentalGroupMap_finiteEtaleFiberProjection,
      ←etaleFundamentalGroupMulEquiv_app_apply P (etaleFundamentalGroupMap g y a)]
    exact he _ _
  have eq := trans u
  change (a.asIso.app Z).hom u = v at h
  rw [h,show coord v=q from coord.apply_symm_apply _,show coord u=1 from coord.apply_symm_apply _] at eq
  refine ⟨a,?_⟩
  change QuotientGroup.mk' N.toSubgroup ((pull g y P) a) = q
  simpa only [show ((pull g y P) a) • (1 : Γ ⧸ N.toSubgroup) =
    QuotientGroup.mk' N.toSubgroup ((pull g y P) a) from congrArg QuotientGroup.mk (mul_one _)] using eq.symm

/-- A single connected finite étale cover tests all blocks, including
representations with coefficients in a finite extension of ℚ_ℓ. -/
theorem exists_cover_preserving_coefficientBlocks {ℓ : ℕ} [Fact ℓ.Prime]
    {E D : Type} [Field E] [Algebra ℚ_[ℓ] E] {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
    [NontriviallyNormedField D] [CompleteSpace D] [NormedAlgebra ℚ_[ℓ] D]
    [Algebra E D] [IsScalarTower ℚ_[ℓ] E D] {J : Type} [Finite J] (r : J → ℕ)
    (σ : (t : J) → Γ →* GL (Fin (r t)) E) (ct : ∀ t, Continuous (restrictScalarsRep b (σ t)))
    (irr : ∀ t, IsIrreducibleAfterScalarExtension D (σ t)) :
    ∃ Y : FiniteEtaleOver X, ConnectedSpace Y.left ∧
      ∀ {C : Scheme.{0}} [ConnectedSpace C] (g : C ⟶ X) (y : GeometricPoint C)
        (P : finiteEtaleFiberFunctor (y.map g) ≅ finiteEtaleFiberFunctor x),
        ConnectedSpace ((finiteEtaleBaseChange g).obj Y).left →
        ∀ t, IsIrreducibleAfterScalarExtension D ((σ t).comp (pull g y P)) := by
  classical
  let : TopologicalSpace E := leftMulMatrixTopology b
  have mapC := continuous_algHom_leftMulMatrixTopology b (IsScalarTower.toAlgHom ℚ_[ℓ] E D)
  have matC (t : J) : Continuous fun g ↦ (σ t g).val.map (algebraMap E D) := by
    have h := Units.continuous_val.comp ((continuous_iff_continuous_restrictScalarsRep b _).mpr (ct t))
    exact continuous_matrix fun i j ↦ mapC.comp (h.matrix_elem i j)
  choose N test using fun t ↦ exists_finiteQuotient_preserving_irreducibility (σ t) (matC t) (irr t)
  have O : IsOpen (⋂ t, (N t : Set Γ)) := isOpen_iInter_of_finite fun t ↦ (N t).toOpenSubgroup.isOpen
  obtain ⟨M,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one O
    (Set.mem_iInter.mpr fun t ↦ (N t).one_mem)
  obtain ⟨Y,conn,lift⟩ := exists_cover_detecting_finiteQuotient x M
  refine ⟨Y,conn,fun {C} _ g y P cp t ↦ test t (pull g y P) (fun q ↦ ?_)⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨v,hv⟩ := lift g y P cp (QuotientGroup.mk a)
  exact ⟨v,QuotientGroup.eq_iff_div_mem.mpr (Set.mem_iInter.mp (sub (QuotientGroup.eq_iff_div_mem.mp hv)) t)⟩

/-- The characteristic polynomials of an actual arithmetic representation
factor over one finite coefficient extension, and one connected cover
ensures absolute irreducibility of all factors after any pullback. -/
theorem coefficientRepresentation_irreducibleBlocksWithCover {ℓ : ℕ} [Fact ℓ.Prime]
    {E D : Type} [Field E] [Algebra ℚ_[ℓ] E] {d r : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
    [NontriviallyNormedField D] [CompleteSpace D] [IsAlgClosed D] [NormedAlgebra ℚ_[ℓ] D]
    [Algebra E D] [IsScalarTower ℚ_[ℓ] E D] (ρ : Γ →* GL (Fin r) E)
    (ct : Continuous (restrictScalarsRep b ρ)) :
    ∃ (L : IntermediateField E D) (l : ℕ) (b' : Module.Basis (Fin l) ℚ_[ℓ] L)
      (J : Finset ℤ) (rank : J → ℕ) (σ : (t : J) → Γ →* GL (Fin (rank t)) L),
      (∀ t, 0 < rank t ∧ Continuous (restrictScalarsRep b' (σ t)) ∧ IsIrreducibleAfterScalarExtension D (σ t)) ∧
      (∀ g, (ρ g).val.charpoly.map (algebraMap E L) = ∏ t, (σ t g).val.charpoly) ∧
      ∃ Y : FiniteEtaleOver X, ConnectedSpace Y.left ∧
        ∀ {C : Scheme.{0}} [ConnectedSpace C] (g : C ⟶ X) (y : GeometricPoint C)
          (P : finiteEtaleFiberFunctor (y.map g) ≅ finiteEtaleFiberFunctor x),
          ConnectedSpace ((finiteEtaleBaseChange g).obj Y).left →
          ∀ t, IsIrreducibleAfterScalarExtension D ((σ t).comp (pull g y P)) := by
  let B := BigEtaleSite.containing X
  obtain ⟨L,l,b',J,rank,σ,blocks,pol⟩ := coefficientRepresentation_irreducibleBlocks B
    (B.obj X (BigEtaleSite.contains_containing _)) x b D ρ ct
  have : IsScalarTower ℚ_[ℓ] L D := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  exact ⟨L,l,b',J,rank,σ,blocks,pol,exists_cover_preserving_coefficientBlocks x b' rank σ
    (fun t ↦ (blocks t).2.1) (fun t ↦ (blocks t).2.2)⟩

end DimensionGrowth
