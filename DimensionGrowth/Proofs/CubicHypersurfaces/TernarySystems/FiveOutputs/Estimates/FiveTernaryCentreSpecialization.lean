/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreBaseChange
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreBaseChange

/-! Specialization at one good prime preserves the rank of the actual
projection centre of five ternary quadrics. Six integral evaluations give
five linear equations on the six coefficients of the centre. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module NumberField
open scoped Classical
namespace DimensionGrowth

/-- Rank of a generator of the projection kernel in the six Veronese
coordinates. At rank three this is definitionally `ternaryFullRankCentre`. -/
def ternaryProjectionRank {k : Type} [Field k] (r : ℕ) (M : NormalForms k 3 5) : Prop :=
  ∃ (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6), Function.Surjective L ∧ L.ker=k ∙ c ∧
    (∀ x,L (sixTernarySquare x)=M.mapValue x) ∧ (sixTernarySymmetric c).rank=r

private def ternaryProbe (R : Type) [CommRing R] : Fin 6 → Vec R 3 :=
  ![![1,0,0],![1,1,0],![1,0,1],![0,1,0],![0,1,1],![0,0,1]]

private def ternaryProbeWeights {R : Type} [CommRing R] (c : Vec R 6) : Vec R 6 :=
  ![c 0-c 1-c 2,c 1,c 2,c 3-c 1-c 4,c 4,c 5-c 2-c 4]

private def centreKernelEquation {R : Type} [CommRing R] (Q : Poly R 3) : Poly R 6 :=
  ∑ j : Fin 6, ternaryProbeWeights X j*C (eval (ternaryProbe R j) Q)

private theorem centreKernelEquation_eval {R k : Type} [CommRing R] [Field k] (φ : R →+* k)
    (Q : Fin 5 → Poly R 3) (M : NormalForms k 3 5) (forms : ∀ i,map φ (Q i)=M.outputs i)
    (L : Vec k 6 →ₗ[k] Vec k 5) (values : ∀ x,L (sixTernarySquare x)=M.mapValue x) (c : Vec k 6) (i : Fin 5) :
    eval₂ φ c (centreKernelEquation (Q i))=L c i := by
  have probe (j : Fin 6) : φ ∘ ternaryProbe R j=ternaryProbe k j := by
    funext u;fin_cases j <;> fin_cases u <;> simp [ternaryProbe]
  have output (j : Fin 6) : φ (eval (ternaryProbe R j) (Q i))=L (sixTernarySquare (ternaryProbe k j)) i := by
    rw [values,MvPolynomial.map_eval,probe,forms]
    rfl
  let ev := eval₂Hom φ c
  have weights (j : Fin 6) : ev (ternaryProbeWeights X j)=ternaryProbeWeights c j := by
    fin_cases j <;> simp [ternaryProbeWeights,ev]
  have expansion : (∑ j : Fin 6,ternaryProbeWeights c j • sixTernarySquare (ternaryProbe k j))=c := by
    funext j;fin_cases j <;> simp [ternaryProbeWeights,sixTernarySquare,ternaryProbe,Fin.sum_univ_succ]
  change ev (centreKernelEquation (Q i))=L c i
  calc
    _ = ∑ j : Fin 6,ternaryProbeWeights c j*L (sixTernarySquare (ternaryProbe k j)) i := by
      simp only [centreKernelEquation,map_sum,map_mul,weights,show ∀ a,ev (C a)=φ a from fun a ↦ eval₂_C ..,output]
    _ = _ := by simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
        congrArg (fun z : Vec k 6 ↦ L z i) expansion

/-- Transfer uses the same specialized vector in the five kernel equations
and in all rank minors. The coefficient tests survive all residue field
extensions, including fields over which the source net does not split. -/
theorem fiveTernary_rankOutputTests (r : ℕ) (positive : 0<r) :
    NormalOutputTests 3 5 (fun _ _ M ↦ ternaryProjectionRank r M) := by
  intro R _ Q
  let A : Mat (Poly R 6) 3 := Matrix.of fun i j ↦ X (sixTernaryEntryIndex i j)
  let g (i : Fin 5) := centreKernelEquation (Q i)
  obtain ⟨V,rank⟩ := determinantFrame_rankTests A r
  let S := V ∪ Finset.univ.image g
  obtain ⟨U,transfer⟩ := polynomialFrame_specialization S
  refine ⟨U,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new ⟨L,c,_,ker,values,rc⟩
  obtain ⟨d,keep⟩ := transfer k l φ ψ same c
  let α := eval₂Hom φ c
  let β := eval₂Hom ψ d
  have oldA : A.map α=sixTernarySymmetric c := by ext i j;exact eval₂_X ..
  have newA : A.map β=sixTernarySymmetric d := by ext i j;exact eval₂_X ..
  have rd : (sixTernarySymmetric d).rank=r := by
    rw [←newA]
    exact (rank k l α β (fun a ha ↦ keep a (Finset.mem_union_left _ ha))).mp (oldA.symm ▸ rc)
  obtain ⟨J,u,sur,nu,jker,read⟩ := fiveTernary_projectionCentre N
  have kc : L c=0 := (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c)
  have member : d∈l ∙ u := by
    rw [←jker,LinearMap.mem_ker]
    funext i
    rw [←centreKernelEquation_eval ψ Q N new J read d i]
    exact (keep (g i) (Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ i)))).mp
      ((centreKernelEquation_eval φ Q M old L values c i).trans (congrFun kc i))
  have nd : d≠0 := by
    intro z
    simp [z] at rd
    omega
  exact ⟨J,u,sur,jker,read,(rank_eq_of_span nd member).symm.trans rd⟩

/-- A number-field certificate for the particular centre rank, with norm
bounded by a fixed power of the original coefficient width. -/
theorem fiveTernary_centreRankCertificate (K : Type) [Field K] [NumberField K] (n r : ℕ) (positive : 0<r) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → geomNormal g 3 5 (ternaryProjectionRank r) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),ρ z≠0 →
          geoForm 3 (map ρ F) ∧ geomNormal (map ρ F) 3 5 (ternaryProjectionRank r) := by
  obtain ⟨D,cert⟩ := normalPresentation_outputCertificate K n 3 5 _ (fiveTernary_rankOutputTests r positive)
  refine ⟨D,?_⟩
  rintro F T big hom width g geo ⟨M,model,rk⟩
  obtain ⟨z,nz,sz,keep⟩ := cert F T big hom width geo M model
  refine ⟨z,nz,sz,?_⟩
  intro l _ ρ good
  obtain ⟨integral,_,N,present,_,transfer⟩ := keep l ρ good
  exact ⟨integral,N,present,transfer rk⟩

end DimensionGrowth
