/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneTopFrequency
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The ordinary and exceptional rank-one supports in the original
coordinates, including the extra displacement conditions for two
distinct scalar values. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

def quadricConicCompatible (M : Mat k N) (B : Fin N → Poly k 3) (w₀ : Vec k N)
    (h : Vec k (N+3)) (v : Vec k N) (u s : k) : Prop :=
  v+u • quadricZeroCentreShift M B (front h) (back h)=s • w₀

/-- Two distinct compatible scalars force h into a four-dimensional
linear space and v onto the one-dimensional output space. -/
theorem quadricConic_free_displacement [NeZero (2:k)] (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B)
    (w₀ : Vec k N) (b : Poly k 2) (repr : ∀ i, quadricZeroCentreRestriction B i=w₀ i • b) :
    ∃ H : Set (Vec (Alg k) (N+3)), complexity H ((N+3)+((N+3)+1)+1) ∧ affineDim H≤4 ∧
      ∀ (h : Vec k (N+3)) (v : Vec k N), (back (m:=N) h) 0≠0 →
      ∀ {u t s r : k}, u≠t → quadricConicCompatible M B w₀ h v u s →
        quadricConicCompatible M B w₀ h v t r → geomGrid H h ∧ ∃ c : k, v=c • w₀ := by
  let W := k ∙ w₀
  have inside (g : Vec k 2) : (fun i ↦ eval g (quadricZeroCentreRestriction B i)) ∈ W := by
    refine Submodule.mem_span_singleton.mpr ⟨eval g b,funext fun i ↦ ?_⟩
    simp only [repr,Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,map_mul,eval_C,mul_comm]
  obtain ⟨A,onto,cut⟩ := quadricZeroCentre_displacement_quotient M sym B hom essential W inside
  let H := planeFieldExtension (Alg k) A.ker
  refine ⟨(H : Set _),quadricZeroCentre_linearSpace_complexity H,?_,?_⟩
  · rw [subspace_affineDim,show finrank (Alg k) H=finrank k A.ker from planeFieldExtension_finrank A.ker]
    have dims := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun] at dims
    have quo := W.finrank_quotient_add_finrank
    rw [finrank_fin_fun] at quo
    have one : finrank k W≤1 := by
      by_cases zero : w₀=0
      · change finrank k (k ∙ w₀)≤1
        rw [zero,Submodule.span_zero_singleton,finrank_bot]
        decide
      · exact (finrank_span_singleton zero).le
    change finrank k ((Vec k N) ⧸ W)+finrank k A.ker=N+3 at dims
    exact_mod_cast (show finrank k A.ker≤4 by omega)
  intro h v hp u t s r ne first second
  have scale {u s : k} (hit : quadricConicCompatible M B w₀ h v u s) :
      v+u • quadricZeroCentreShift M B (front h) (back h)∈W :=
    Submodule.mem_span_singleton.mpr ⟨s,hit.symm⟩
  obtain ⟨vIn,DIn⟩ := quadricZeroCentre_twoScalars_in_output W v _ ne (scale first) (scale second)
  refine ⟨?_,?_⟩
  · change h ∈ planeFieldPoints k (planeFieldExtension (Alg k) A.ker)
    rw [planeFieldPoints_extension,LinearMap.mem_ker]
    have zero := (cut (front h) (back h) hp).mpr DIn
    rwa [show Fin.append (front (m:=N) h) (back (m:=N) h)=h from Fin.append_castAdd_natAdd] at zero
  · obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp vIn
    exact ⟨c,eq.symm⟩

private theorem conicUnivComplexity (k : Type) [Field k] (n : ℕ) :
    complexity (Set.univ : Set (Vec k n)) (n+(n+1)+1) := by
  let H : Chart k n := ⟨[],[]⟩
  exact ⟨by omega,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩

theorem quadricConic_ordinary_supports (N : ℕ) (pos : 2≤N) :
    ∃ L, ∀ (k : Type) [Field k] [NeZero (2:k)] (M : Mat k N), M.IsSymm →
      ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      ∀ (w₀ : Vec k N) (b : Poly k 2), (∀ i, quadricZeroCentreRestriction B i=w₀ i • b) →
      ∃ S T : Set (Vec (Alg k) ((N+3)+N)), complexity S L ∧ codimAtLeast S (N-2) ∧
        complexity T L ∧ codimAtLeast T (2*N-2) ∧
        ∀ (h : Vec k (N+3)) (v : Vec k N), (back (m:=N) h) 0≠0 →
          (∀ u s, quadricConicCompatible M B w₀ h v u s → geomGrid S (Fin.append h v)) ∧
          (∀ u t s r, u≠t → quadricConicCompatible M B w₀ h v u s →
            quadricConicCompatible M B w₀ h v t r → geomGrid T (Fin.append h v)) := by
  let n := N+3
  let c := n+(n+1)+1
  obtain ⟨K,full⟩ := quadricConic_parametrized_support n N 2 c 2
  obtain ⟨L,free⟩ := quadricConic_parametrized_support n N 1 c 0
  refine ⟨max K L,?_⟩
  intro k _ _ M sym B hom essential w₀ b repr
  obtain ⟨H,cH,dH,two⟩ := quadricConic_free_displacement M sym B hom essential w₀ b repr
  let D := quadricZeroCentreShiftPolynomials M B
  let E : Fin 2 → Fin N → Poly k n := ![D,fun i ↦ C (w₀ i)]
  have deg (j : Fin 2) (i : Fin N) : (E j i).totalDegree≤2 := by
    fin_cases j
    · exact (quadricZeroCentre_shiftPolynomials_homogeneous M B hom i).totalDegree_le
    · simp [E]
  obtain ⟨S,cS,dS,inS⟩ := full k Set.univ E n (conicUnivComplexity _ _) (affineDim_univ n).le deg
  obtain ⟨T,cT,dT,inT⟩ := free k H (fun _ i ↦ C (w₀ i)) 4 cH dH (by simp)
  refine ⟨S,T,cS.enlarge (le_max_left ..),Or.inr ⟨by omega,?_⟩,cT.enlarge (le_max_right ..),Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [show n+N-(N-2)=n+2 by omega]; exact dS
  · rw [show n+N-(2*N-2)=4+1 by dsimp [n]; omega]; exact dT
  intro h v hp
  refine ⟨?_,?_⟩
  · intro u s hit
    refine inS h v (Set.mem_univ _) ⟨![-u,s],?_⟩
    intro i
    have val := quadricZeroCentre_shiftPolynomials_eval M B (front h) (back h) i
    rw [show Fin.append (front (m:=N) h) (back (m:=N) h)=h from Fin.append_castAdd_natAdd] at val
    have eq := congrFun hit i
    change v i+u*quadricZeroCentreShift M B (front h) (back h) i=s*w₀ i at eq
    simp only [Fin.sum_univ_two,E,Matrix.cons_val_zero,Matrix.cons_val_one,eval_C,D,val]
    linear_combination eq
  · intro u t s r ne first second
    obtain ⟨inH,x,hx⟩ := two h v hp ne first second
    exact inT h v inH ⟨fun _ ↦ x,fun i ↦ by simpa using congrFun hx i⟩

theorem quadricConic_exceptional_supports (N : ℕ) :
    ∃ L, ∀ (k : Type) [Field k] [NeZero (2:k)] (F : Poly k (N+3)), F.IsHomogeneous 3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      quadricZeroCentreTangentEssential M B → ∀ (w₀ : Vec k N) (b : Poly k 2), b≠0 →
      (∀ i, quadricZeroCentreRestriction B i=w₀ i • b) →
      ∃ S T : Set (Vec (Alg k) ((N+3)+(N+3))), complexity S L ∧ codimAtLeast S (N+1) ∧
        complexity T L ∧ codimAtLeast T (2*N+1) ∧
        ∀ h w : Vec k (N+3), (back (m:=N) h) 0≠0 →
          let top := fun u μ ↦ quadricConicCompatible M B w₀ h (front w) u (-u*μ) ∧
            quadricConicExceptional F b h w u μ
          (∀ u μ, top u μ → geomGrid S (Fin.append h w)) ∧
          (∀ u t μ ν, u≠t → top u μ → top t ν → geomGrid T (Fin.append h w)) := by
  let n := N+3
  let c := n+(n+1)+1
  let y := (0:Fin 3).natAdd N
  obtain ⟨K,full⟩ := quadricConic_lifted_support n 2 c 3
  obtain ⟨L,free⟩ := quadricConic_lifted_support n 1 c 0
  refine ⟨max K L,?_⟩
  intro k _ _ F cubic M sym B hom essential w₀ b nb repr
  obtain ⟨H,cH,dH,two⟩ := quadricConic_free_displacement M sym B hom essential w₀ b repr
  obtain ⟨v₀,frequency⟩ := quadricConic_top_frequency_model F b nb M B w₀
  let A := quadricConicTwistPolynomials F M B
  let E : Fin 2 → Fin n → Poly k n := ![A,fun i ↦ C (v₀ i)]
  have deg (j : Fin 2) (i : Fin n) : (E j i).totalDegree≤3 := by
    fin_cases j
    · exact quadricConic_twistPolynomials_degree F cubic M B hom i
    · simp [E]
  obtain ⟨S,cS,dS,inS⟩ := full k Set.univ y E n (conicUnivComplexity _ _) (affineDim_univ n).le deg
  obtain ⟨T,cT,dT,inT⟩ := free k H y (fun _ i ↦ C (v₀ i)) 4 cH dH (by simp)
  refine ⟨S,T,cS.enlarge (le_max_left ..),Or.inr ⟨by omega,?_⟩,cT.enlarge (le_max_right ..),Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [show n+n-(N+1)=n+2 by dsimp [n]; omega]; exact dS
  · rw [show n+n-(2*N+1)=4+1 by dsimp [n]; omega]; exact dT
  intro h w hp top
  refine ⟨?_,?_⟩
  · intro u μ hu
    refine inS h w (Set.mem_univ _) hp ⟨![-u,-u*μ],fun i ↦ ?_⟩
    simpa only [Fin.sum_univ_two,E,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,eval_C,A,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] using congrFun (frequency h w u μ hu.1 hu.2) i
  · intro u t μ ν ne hu ht
    have Hh := (two h (front w) hp ne hu.1 ht.1).1
    obtain ⟨x,eq⟩ := quadricConic_two_frequency_model _ _ _ ne (frequency h w u μ hu.1 hu.2)
      (frequency h w t ν ht.1 ht.2)
    exact inT h w Hh hp ⟨fun _ ↦ x,fun i ↦ by simpa using congrFun eq i⟩

end DimensionGrowth
