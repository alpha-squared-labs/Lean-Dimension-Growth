/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearBaseCurves
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents

/-! The full geometric projective base away from a plane or an integral
plane conic. All components are then honest projective lines or points. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {f : ℕ}

private theorem component_isLinear (M : NormalForms k 4 f) (four : 4≤f)
    (noPlane : ¬containsPlane M.base) (noConic : ¬M.vanishesOnPlaneConic 3)
    (Z : Set (Vec k 4)) (cone : closedCone Z) (prime : (vanishingIdeal k Z).IsPrime)
    (base : ∀ x∈Z,M.mapValue x=0) :
    ∃ U : Submodule k (Vec k 4), finrank k U≤2 ∧ Z=(U:Set _) := by
  have pts := Set.ne_empty_iff_nonempty.mp (show Z≠∅ from fun e ↦ prime.ne_top (e ▸ vanishingIdeal_empty))
  have origin : 0∈Z := by obtain ⟨x,hx⟩ := pts; simpa using cone.2 0 x hx
  obtain ⟨d,dim⟩ := affineDim_nat_of_point pts
  by_cases small : d≤1
  · by_cases positive : ∃ v∈Z, v≠0
    · obtain ⟨v,hv,nz⟩ := positive
      let U := k ∙ v
      have rk : finrank k U=1 := finrank_span_singleton nz
      have sub : (U:Set _)⊆Z := by
        intro w hw
        obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact cone.2 a v hv
      exact ⟨U,by omega,(closedSet_eq_of_topDimension sub (subspace_zeroLocus U) prime
        (subspace_affineDim U) (by rw [rk,dim];exact_mod_cast small)).symm⟩
    · exact ⟨⊥,by simp,Set.Subset.antisymm (fun x hx ↦ Classical.byContradiction
        (fun h ↦ positive ⟨x,hx,h⟩)) (fun x (hx : x=0) ↦ hx ▸ origin)⟩
  let U := Submodule.span k Z
  have lower := affineDim_mono (Submodule.subset_span : Z⊆(U:Set _))
  rw [dim,subspace_affineDim] at lower
  have le : d≤finrank k U := by exact_mod_cast lower
  have bot := quaternaryBase_properSpan M four Z cone prime base dim (by omega)
  have cap := U.finrank_lt (show U≠⊤ from bot)
  rw [finrank_fin_fun] at cap
  by_cases full : d=finrank k U
  · have spanPrime := (subspaceIdeal_dimension U (show finrank k U=(d-1)+1 by omega)).1.2.1
    have eq := closedSet_eq_of_topDimension (Submodule.subset_span : Z⊆(U:Set _)) cone.1 spanPrime dim
      (by rw [subspace_affineDim,←full])
    by_cases low : finrank k U≤2
    · exact ⟨U,low,eq⟩
    · exact (noPlane ⟨U,by omega,fun x hx ↦ base x.rep (eq.symm ▸ hx)⟩).elim
  · exact (quaternaryBase_planeCurve M Z cone prime base (by simpa [show d=2 by omega] using dim)
      (by change finrank k U=3;omega)).elim (fun h ↦ (noPlane h).elim) (fun h ↦ (noConic h).elim)

/-- When a system has neither a base plane nor an integral base conic,
its whole projective zero set is a finite union of linear loci of
vector dimension at most two. -/
theorem quaternaryBase_finiteLinearCover (M : NormalForms k 4 f) (four : 4≤f)
    (noPlane : ¬containsPlane M.base) (noConic : ¬M.vanishesOnPlaneConic 3) :
    ∃ A : Finset (Submodule k (Vec k 4)), (∀ U∈A,finrank k U≤2) ∧
      M.base=⋃ U∈A,linearPoints U := by
  classical
  let I := Ideal.span (Set.range M.outputs)
  let T := I.minimalPrimes
  let : Fintype T := (I.finite_minimalPrimes_of_isNoetherianRing _).fintype
  have zero {x : Vec k 4} : x∈zeroLocus k I ↔ M.mapValue x=0 := by
    rw [show I=Ideal.span (Set.range M.outputs) from rfl,zeroLocus_span]
    change (∀ g∈Set.range M.outputs,aeval x g=0) ↔ _
    rw [Set.forall_mem_range]
    exact ⟨fun h ↦ _root_.funext h,fun h i ↦ congrFun h i⟩
  have hom : I.IsHomogeneous (homogeneousSubmodule (Fin 4) k) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨2,M.quadratic i⟩
  have parts (j:T) : ∃ U : Submodule k (Vec k 4), finrank k U≤2 ∧ zeroLocus k j.val=(U:Set _) := by
    have same := (vanishingIdeal_zeroLocus_eq_radical (K:=k) j.val).trans j.property.isPrime.isRadical.radical
    have cm := homogeneous_minimal_prime hom j.property
    exact component_isLinear M four noPlane noConic _ ⟨by rw [algebraicSet,same],
      fun a x hx ↦ homogeneous_zeroLocus_smul _ (fun _ hg t ↦ homogeneousComponent_mem_of_mem cm hg t) hx a⟩
      (same.symm ▸ j.property.isPrime) (fun x hx ↦ zero.mp (zeroLocus_anti_mono j.property.le hx))
  choose U rank eq using parts
  refine ⟨Finset.univ.image U,fun W hw ↦ by obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw;exact rank j,?_⟩
  ext p
  simp only [Set.mem_iUnion,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro hp
    have le : I≤vanishingIdeal k {p.rep} := fun g hg ↦
      (mem_vanishingIdeal_singleton_iff p.rep g).mpr (zero.mpr hp g hg)
    obtain ⟨P,mem,sub⟩ := Ideal.exists_minimalPrimes_le le
    let j : T := ⟨P,mem⟩
    have pt : p.rep ∈ zeroLocus k j.val := fun g hg ↦ (mem_vanishingIdeal_singleton_iff p.rep g).mp (sub hg)
    exact ⟨U j,⟨j,rfl⟩,show p.rep∈(U j : Set _) from eq j ▸ pt⟩
  · rintro ⟨_,⟨j,rfl⟩,hp⟩
    exact zero.mp (zeroLocus_anti_mono j.property.le ((eq j).symm ▸ (show p.rep∈U j from hp)))

end DimensionGrowth
