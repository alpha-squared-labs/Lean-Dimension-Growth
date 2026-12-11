/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreLinearShift
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! The joint exceptional space for an unrestricted scalar family at
a zero centre. Displacement and tangential frequency each satisfy one
surjective quotient test on separate coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

theorem quadricZeroCentre_linearSpace_complexity {n : ℕ} (E : Submodule k (Vec k n)) :
    complexity (E : Set (Vec k n)) (n+(n+1)+1) := by
  obtain ⟨fs,len,hom,locus⟩ := subspace_boundedLinearEquations E
  let H : Chart k n := ⟨fs,[]⟩
  have eq : (E : Set _) = H.carrier := by
    rw [←locus,zeroLocus_span]
    ext x
    simp [H,Chart.carrier,MvPolynomial.aeval_eq_eval]
  rw [eq]
  apply Chart.complexity_carrier (b := n+1)
  exact ⟨by simp [H]; omega,fun F h ↦ (hom F (by simpa [H] using h)).totalDegree_le.trans (by omega)⟩

private theorem zeroCentre_joint_kernel (W V : Submodule k (Vec k N))
    (A : Vec k (N+3) →ₗ[k] ((Vec k N) ⧸ W)) (onto : Function.Surjective A) :
    ∃ T : Submodule k (Vec k ((N+3)+N)),
      finrank k T + (N-finrank k W)+(N-finrank k V) = (N+3)+N ∧
      ∀ h v, Fin.append h v ∈ T ↔ A h=0 ∧ v ∈ V := by
  let f : Vec k ((N+3)+N) →ₗ[k] Vec k (N+3) := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd N)
  let g : Vec k ((N+3)+N) →ₗ[k] Vec k N := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd (N+3))
  let J := (A.comp f).prod (V.mkQ.comp g)
  have test (h : Vec k (N+3)) (v : Vec k N) : J (Fin.append h v)=(A h,V.mkQ v) := by
    change (A (fun i ↦ Fin.append h v (i.castAdd N)),V.mkQ (fun i ↦ Fin.append h v (i.natAdd (N+3))))=_
    simp
  have sur : Function.Surjective J := by
    rintro ⟨a,b⟩
    obtain ⟨h,rfl⟩ := onto a
    obtain ⟨v,rfl⟩ := V.mkQ_surjective b
    exact ⟨Fin.append h v,test h v⟩
  refine ⟨J.ker,?_,?_⟩
  · have dims := J.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,finrank_fin_fun] at dims
    have q := W.finrank_quotient_add_finrank
    have q' := V.finrank_quotient_add_finrank
    rw [finrank_fin_fun] at q q'
    omega
  · intro h v
    rw [LinearMap.mem_ker,test,Prod.mk_eq_zero]
    exact and_congr_right fun _ ↦ Submodule.Quotient.mk_eq_zero V

/-- Prescribe the frequency in any subspace V; the displacement still lies in the binary output space W. -/
theorem quadricZeroCentre_frequencySubspace_support [NeZero (2:k)] (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2) (essential : quadricZeroCentreTangentEssential M B) :
    ∃ (W : Submodule k (Vec k N)),
      finrank k W ≤ 3 ∧ (∀ z : Vec k 2, (fun i ↦ eval z (quadricZeroCentreRestriction B i)) ∈ W) ∧
      ∀ V : Submodule k (Vec k N), ∃ T : Set (Vec (Alg k) ((N+3)+N)),
        complexity T (((N+3)+N)+(((N+3)+N)+1)+1) ∧ codimAtLeast T ((N-finrank k W)+(N-finrank k V)) ∧
      ∀ d p v, p 0 ≠ 0 → (geomGrid T (Fin.append (Fin.append d p) v) ↔ v ∈ V ∧ quadricZeroCentreShift M B d p ∈ W) := by
  let Q := quadricZeroCentreRestriction B
  have quad (i) : (Q i).IsHomogeneous 2 := homogeneous_linearPullback _ (hom i)
  let J := (binaryMomentRows Q).mulVecLin
  let W := LinearMap.range J
  have cap : finrank k W ≤ 3 := J.finrank_range_le.trans_eq (finrank_fin_fun k)
  have inside (z : Vec k 2) : (fun i ↦ eval z (Q i)) ∈ W := ⟨binaryMomentValue z,
    funext fun i ↦ (binaryMomentRows_eval Q quad z i).symm⟩
  obtain ⟨A,onto,shift⟩ := quadricZeroCentre_displacement_quotient M sym B hom essential W inside
  refine ⟨W,cap,inside,fun V ↦ ?_⟩
  obtain ⟨E,dimension,member⟩ := zeroCentre_joint_kernel W V A onto
  rw [Nat.add_assoc] at dimension
  let G := planeFieldExtension (Alg k) E
  refine ⟨(G : Set _),quadricZeroCentre_linearSpace_complexity G,Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [subspace_affineDim,show finrank (Alg k) G = finrank k E from planeFieldExtension_finrank E]
    have eq : finrank k E = (N+3)+N-((N-finrank k W)+(N-finrank k V)) := Nat.eq_sub_of_add_eq dimension
    exact_mod_cast eq.le
  · intro d p v hp
    change Fin.append (Fin.append d p) v ∈ planeFieldPoints k (planeFieldExtension (Alg k) E) ↔ _
    rw [planeFieldPoints_extension,member,shift d p hp,and_comm]

/-- For the actual binary coefficients one can use their three
monomial columns as an output space. Its dimension is at most three.
Over p_y nonzero, the exceptional joint space has codimension twice
the codimension of this space, before any further Veronese conditions. -/
theorem quadricZeroCentre_freeScalar_support [NeZero (2:k)] (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2) (essential : quadricZeroCentreTangentEssential M B) :
    ∃ (W : Submodule k (Vec k N)) (T : Set (Vec (Alg k) ((N+3)+N))),
      finrank k W ≤ 3 ∧ (∀ z : Vec k 2, (fun i ↦ eval z (quadricZeroCentreRestriction B i)) ∈ W) ∧
      complexity T (((N+3)+N)+(((N+3)+N)+1)+1) ∧ codimAtLeast T (2*(N-finrank k W)) ∧
      ∀ d p v, p 0 ≠ 0 → (geomGrid T (Fin.append (Fin.append d p) v) ↔ v ∈ W ∧ quadricZeroCentreShift M B d p ∈ W) := by
  obtain ⟨W,cap,inside,bound⟩ := quadricZeroCentre_frequencySubspace_support M sym B hom essential
  obtain ⟨T,ct,dt,hit⟩ := bound W
  exact ⟨W,T,cap,inside,ct,by simpa [two_mul] using dt,hit⟩

end DimensionGrowth
