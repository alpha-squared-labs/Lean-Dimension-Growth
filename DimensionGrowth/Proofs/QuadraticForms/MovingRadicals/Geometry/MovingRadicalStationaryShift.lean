/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOrdinaryRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreStationary
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The stationary displacement over a fixed nonsingular principal block of a
moving pencil. On each normal fibre its tangent coordinates form a translate
of a subspace of dimension at most N-r. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] {N r : ℕ}

/-- The tangential gradient vanishes on a constructible shift locus of
codimension at least r, with one rank-r minor inverted. -/
theorem stationaryShifts [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (P : Pencil k N) {F : Poly k (N+2)} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (I : Fin r ↪ Fin N) :
    let S := {h : Vec k (N+2) | ((P.matrix (back h)).submatrix I I).det≠0 ∧
        front (m:=N) (n:=2) (gradientAt F h)=0}
    complexity S ((N+2)+(N+r+3)+1) ∧ dimAtMost S (2+(N-r):ℕ) := by
  intro S
  let A := ((pencilPolynomial P).submatrix I I).det
  have val (p : Vec k 2) : eval p A=((P.matrix p).submatrix I I).det := by
    rw [show A=((pencilPolynomial P).submatrix I I).det from rfl,RingHom.map_det,←P.eval_matrix p]; rfl
  have deg : A.totalDegree≤r := by
    simpa using totalDegree_det_le (M:=(pencilPolynomial P).submatrix I I)
      (fun i j ↦ Pencil.entry_degree P (I i) (I j))
  let U : Chart k (N+2) := ⟨List.ofFn (fun i : Fin N ↦ pderiv (i.castAdd 2) F),[rename (Fin.natAdd N) A]⟩
  have eq : S=U.carrier := by
    ext h
    change (_ ∧ _=0) ↔ (∀ f∈List.ofFn (fun i : Fin N ↦ pderiv (i.castAdd 2) F),eval h f=0) ∧
      (∀ f∈[rename (Fin.natAdd N) A],eval h f≠0)
    simp only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,List.mem_singleton,forall_eq,eval_rename]
    rw [show h ∘ Fin.natAdd N=back h from rfl,val]
    exact ⟨fun h ↦ ⟨fun i ↦ congrFun h.2 i,h.1⟩,fun h ↦ ⟨h.2,funext h.1⟩⟩
  have cb : U.bounded (N+r+3) := by
    refine ⟨by simp [U];omega,?_⟩
    intro f hf
    rcases List.mem_append.mp hf with head | tail
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp head
      exact (show (pderiv (i.castAdd 2) F).IsHomogeneous 2 from hom.pderiv).totalDegree_le.trans (by omega)
    · obtain rfl : f=rename (Fin.natAdd N) A := List.mem_singleton.mp tail
      exact ((totalDegree_rename_le ..).trans deg).trans (by omega)
  have cx := eq ▸ Chart.complexity_carrier cb
  refine ⟨cx,?_⟩
  apply incidence_dimension_over_tail (d:=2) (e:=N-r) S ⟨_,cx⟩ Set.univ
    (Or.inr ⟨2,affineDim_univ 2,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro p
  let M := P.matrix p
  have head (d : Vec k N) : front (n:=2) (Fin.append d p)=d := funext (Fin.append_left d p)
  have tail (d : Vec k N) : back (m:=N) (Fin.append d p)=p := funext (Fin.append_right d p)
  have test (d : Vec k N) (hd : Fin.append d p∈S) : (M.submatrix I I).det≠0 ∧
      (2:k) • (M *ᵥ d)+(fun i ↦ eval p (P.b i))=0 := by
    obtain ⟨minor,crit⟩ := hd
    rw [Pencil.ZeroCentre.tangentGradient P hom model,head,tail] at crit
    exact ⟨by rwa [tail] at minor,crit⟩
  by_cases hit : (M.submatrix I I).det≠0
  · have lower := (flagFrame_rank_iff_minor M r).mpr ⟨I,I,hit⟩
    have dims := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
    apply dimAtMost_of_affineDim_le
    have cap := fibreDimension_of_sub_mem M.mulVecLin.ker {d | Fin.append d p∈S} (by
      intro d hd e he
      have same := add_right_cancel ((test d hd).2.trans (test e he).2.symm)
      change M *ᵥ (d-e)=0
      rw [mulVec_sub,sub_eq_zero]
      exact (smul_right_injective _ (NeZero.ne (2:k))) same)
    exact (affineDim_le_of_dimAtMost cap).trans (by exact_mod_cast (show finrank k M.mulVecLin.ker≤N-r by omega))
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun d hd ↦ hit (test d hd).1))

end DimensionGrowth.MovingRadical
