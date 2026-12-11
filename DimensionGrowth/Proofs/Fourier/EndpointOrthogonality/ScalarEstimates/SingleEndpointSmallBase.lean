/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointGaloisHull
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.QuadraticLevelDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! A common projective zero set with at most one point forces all
conjugate free directions into a single extra vector dimension. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

/-- The normal projection of every conjugate free plane lies in the
common zero set of the quadrics, in the original geometric frame. -/
theorem endpointConjugate_normalZero (E : Endpoint k n f t) (two : (2 : Alg k) ≠ 0)
    (σ : Alg k ≃ₐ[k] Alg k) (z : Vec (Alg k) n)
    (hz : z ∈ geometricPlaneAction n σ (geometricEndpointFreePlane E)) :
    ∀ i, eval (E.frame z).2 (E.H i) = 0 := by
  let U := geometricEndpointFreePlane E
  let V := geometricPlaneAction n σ U
  have first := geometricEndpointFreePlane_laws E
  have second : endpointPlaneLaws E V := endpointPlaneLaws_conjugate E U first σ
  have vanish := (endpointSumOfFreePlanes E U V first second two).1
  intro i
  let u := E.frame.symm (Pi.single i 1,0)
  have hu : u ∈ U := by
    change (E.frame (E.frame.symm _)).2 = 0
    rw [E.frame.apply_symm_apply]
  have sum := vanish (u+z) (Submodule.mem_sup.mpr ⟨u,hu,z,hz,rfl⟩)
  have zero : eval z (geometric E.F) = 0 := second.1 z hz
  rw [E.eqn] at zero
  rw [E.eqn,map_add,show E.frame u = (Pi.single i 1,0) from E.frame.apply_symm_apply _] at sum
  simp only [Prod.fst_add,Prod.snd_add,zero_add] at sum
  change (Pi.single i 1+(E.frame z).1) ⬝ᵥ (fun j ↦ eval (E.frame z).2 (E.H j)) +
    eval (E.frame z).2 E.G = 0 at sum
  rw [add_dotProduct,single_one_dotProduct] at sum
  change dot (E.frame z).1 (fun j ↦ eval (E.frame z).2 (E.H j))+eval (E.frame z).2 E.G = 0 at zero
  change eval (E.frame z).2 (E.H i)+dot (E.frame z).1 _ +eval (E.frame z).2 E.G = 0 at sum
  rw [add_assoc,zero,add_zero] at sum
  exact sum

/-- If all normal projections lie in one vector line, the original
free space and a single conjugate generate the Galois hull. -/
theorem endpointConjugates_of_commonNormalLine (E : Endpoint k n f t) (v : Vec (Alg k) t)
    (normal : ∀ (τ : Alg k ≃ₐ[k] Alg k) z, z ∈ geometricPlaneAction n τ (geometricEndpointFreePlane E) →
      (E.frame z).2 ∈ (Alg k) ∙ v) :
    ∃ σ : Alg k ≃ₐ[k] Alg k, ∀ τ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction n τ (geometricEndpointFreePlane E) ≤
      geometricEndpointFreePlane E ⊔ geometricPlaneAction n σ (geometricEndpointFreePlane E) := by
  classical
  let U := geometricEndpointFreePlane E
  let V (σ : Alg k ≃ₐ[k] Alg k) := geometricPlaneAction n σ U
  by_cases all : ∀ σ, V σ ≤ U
  · exact ⟨AlgEquiv.refl,fun τ ↦ (all τ).trans le_sup_left⟩
  obtain ⟨σ,foreign⟩ := not_forall.mp all
  obtain ⟨y,hy,ny⟩ := not_le_iff_exists_mem_notMem.mp foreign
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (normal σ y hy)
  have nonzero : a ≠ 0 := fun eq ↦ ny (show (E.frame y).2 = 0 by rw [←ha,eq,zero_smul])
  refine ⟨σ,fun τ z hz ↦ ?_⟩
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (normal τ z hz)
  let c := d/a
  have free : z-c • y ∈ U := by
    change (E.frame (z-c • y)).2 = 0
    rw [map_sub,map_smul]
    change (E.frame z).2-c • (E.frame y).2 = 0
    rw [←ha,←hd,smul_smul,show c*a = d from div_mul_cancel₀ _ nonzero,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,free,_,(V σ).smul_mem c hy,sub_add_cancel _ _⟩

theorem endpointConjugates_of_radialBase (E : Endpoint k n f t) (two : (2 : Alg k) ≠ 0)
    (v : Vec (Alg k) t) (base : ∀ x, (∀ i, eval x (E.H i) = 0) → x ∈ (Alg k) ∙ v) :
    ∃ σ : Alg k ≃ₐ[k] Alg k, ∀ τ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction n τ (geometricEndpointFreePlane E) ≤
      geometricEndpointFreePlane E ⊔ geometricPlaneAction n σ (geometricEndpointFreePlane E) :=
  endpointConjugates_of_commonNormalLine E v fun τ z hz ↦ base _ (endpointConjugate_normalZero E two τ z hz)

def endpointNormalForms (E : Endpoint k n f t) (indep : LinearIndependent (Alg k) E.H) :
    NormalForms (Alg k) t f := ⟨E.H,E.quad,indep,E.G,E.cubic⟩

/-- A homogeneous system with at most one projective base point has
all its affine zeros on one geometric radial line, including for empty base. -/
theorem normalForms_radialBase_of_subsingleton (M : NormalForms k t f) (small : M.base.Subsingleton) :
    ∃ v : Vec k t, ∀ x, (∀ i, eval x (M.outputs i) = 0) → x ∈ k ∙ v := by
  classical
  have cone (x : Vec k t) (ne : x ≠ 0) (root : ∀ i, eval x (M.outputs i) = 0) :
      ∃ P ∈ M.base, x ∈ k ∙ P.rep := by
    let P := Projectivization.mk k x ne
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k x ne
    have rep : (a:k) • x = P.rep := ha
    refine ⟨P,?_,Submodule.mem_span_singleton.mpr ⟨(a:k)⁻¹,?_⟩⟩
    · change M.mapValue P.rep = 0
      rw [←rep]
      funext i
      change eval ((a:k) • x) (M.outputs i) = 0
      rw [(M.quadratic i).eval_smul,root,mul_zero]
    · rw [←rep,smul_smul,inv_mul_cancel₀ a.ne_zero,one_smul]
  rcases M.base.eq_empty_or_nonempty with empty | ⟨P,hP⟩
  · refine ⟨0,fun x root ↦ ?_⟩
    by_cases ne : x = 0
    · rw [ne]; exact Submodule.zero_mem _
    obtain ⟨Q,hQ,_⟩ := cone x ne root
    exact (empty ▸ hQ : Q ∈ (∅ : Set _)).elim
  · refine ⟨P.rep,fun x root ↦ ?_⟩
    by_cases ne : x = 0
    · rw [ne]; exact Submodule.zero_mem _
    obtain ⟨Q,hQ,hx⟩ := cone x ne root
    exact (small hQ hP) ▸ hx

/-- A finite projective base bounds each incidence slice over a fixed
nonzero scalar by one. The geometric normal mask can be arbitrary. -/
theorem singleEndpointIncidence_finiteBase (E : Endpoint k n f t)
    (indep : LinearIndependent (Alg k) E.H) (finite : (endpointNormalForms E indep).base.Finite)
    {b : ℕ} (mask : complexity E.openSet b) (v : Vec (Alg k) f) :
    dimAtMost (singleEndpointIncidence E v) 2 := by
  let M := endpointNormalForms E indep
  obtain ⟨B,bounded⟩ := singleEndpointIncidence_complexity n f t b
  apply incidence_dimension_over_tail (d := 1) (e := 1) _ ⟨B,bounded k E mask v⟩ Set.univ
    (Or.inr ⟨1,affineDim_univ 1,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  let y (i : Fin f) := -(v i)/(a 0)
  apply dimAtMost_subset _ (normalForms_finiteBase_fibers M finite y)
  intro u hu
  have head : front (Fin.append u a) = u := funext (Fin.append_left u a)
  have last : Fin.append u a (Fin.last t) = a 0 := Fin.append_right u a 0
  obtain ⟨ne,_,eq⟩ := hu
  rw [last] at ne
  rw [head,last] at eq
  apply funext
  intro i
  change eval u (E.H i) = -(v i)/(a 0)
  exact (eq_div_iff ne).mpr ((mul_comm ..).trans (eq i))

/-- The complete four-normal transform from the model's projective
base alone when that base contains at most one geometric point. -/
theorem fourNormalSingle_of_subsingletonBase (f b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (ψ : AddChar k ℂ) (indep : LinearIndependent (Alg k) E.H),
      ψ ≠ 1 → ringChar k ≠ 2 → complexity E.openSet b → (endpointNormalForms E indep).base.Subsingleton →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧
          (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  obtain ⟨C,B,bound⟩ := fourNormalSingle_of_twoGeneratingConjugates f b
  refine ⟨C,B,?_⟩
  intro k _ _ E ψ indep nontriv odd mask small
  apply bound k E ψ nontriv odd mask (singleEndpointIncidence_finiteBase E indep small.finite mask)
  obtain ⟨v,base⟩ := normalForms_radialBase_of_subsingleton (endpointNormalForms E indep) small
  have two : (2:Alg k) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
  exact endpointConjugates_of_radialBase E two v base

end DimensionGrowth
