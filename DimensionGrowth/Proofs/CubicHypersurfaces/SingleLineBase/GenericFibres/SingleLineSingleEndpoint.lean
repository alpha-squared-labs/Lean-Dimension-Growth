/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointSmallBase
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointFrame
import all DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces

/-! The original single transform in the single-line count with small nonzero fibres. All conjugates of the
geometric free plane project into a binary vector plane. Two independent
projected directions suffice to test vanishing of the residual cubic on
the entire Galois hull. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n f t : ℕ}

/-- The scalar normalization in the original single endpoint is exactly
the Fourier transform of the masked centered indicator on the ground field. -/
theorem singleEndpoint_original_eq_centeredFT [Fintype k] (E : Endpoint k n f t)
    (ψ : AddChar k ℂ) (nontriv : ψ≠1) (l : Vec k n) :
    E.original ψ 0 l false=singleFT ψ (centered E.F {x | geomGrid E.openSet x}) l := by
  classical
  let S := {x | geomGrid E.openSet x}
  let T (x : Vec k n) (b : k) := if x∈S ∧ b≠0 then ψ (b*eval x E.F+dot l x) else 0
  have slice (b : k) : (if b≠0 then phaseSum ψ S (fun x ↦ b*eval x E.F+dot l x) else 0)=
      ∑ x,T x b := by
    by_cases nz : b=0 <;> simp [T,phaseSum,nz]
  have point (x) : centered E.F S x*ψ (dot l x)=(Fintype.card k:ℂ)⁻¹*∑ b,T x b := by
    by_cases hx : x∈S
    · rw [centered_point_scalars ψ nontriv E.F S x hx,mul_assoc,Finset.sum_mul]
      apply congrArg ((Fintype.card k:ℂ)⁻¹*·)
      exact Finset.sum_congr rfl fun b _ ↦ by by_cases nz : b=0 <;> simp [T,hx,nz,AddChar.map_add_eq_mul]
    · simp [T,centered,hx]
  rw [singleEndpoint_original_normalization,singleFT]
  change (Fintype.card k:ℂ)⁻¹*(∑ b,if b≠0 then phaseSum ψ S _ else 0)=∑ x,centered E.F S x*ψ (dot l x)
  simp_rw [slice,point]
  rw [←Finset.mul_sum,Finset.sum_comm]

/-- Projecting to the scalar bounds the incidence by two when each
normal fibre retained on the actual endpoint open has dimension at most one. -/
theorem singleEndpointIncidence_retainedFibres (E : Endpoint k n f t)
    (indep : LinearIndependent (Alg k) E.H)
    (levels : ∀ y,dimAtMost {u | u∈E.normalOpen ∧ (endpointNormalForms E indep).mapValue u=y} 1)
    {b : ℕ} (mask : complexity E.openSet b) (v : Vec (Alg k) f) :
    dimAtMost (singleEndpointIncidence E v) 2 := by
  obtain ⟨B,bounded⟩ := singleEndpointIncidence_complexity n f t b
  apply incidence_dimension_over_tail (d:=1) (e:=1) _ ⟨B,bounded k E mask v⟩ Set.univ
    (Or.inr ⟨1,affineDim_univ 1,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  let y (i : Fin f) := -(v i)/(a 0)
  apply dimAtMost_subset _ (levels y)
  intro u hu
  have head : front (Fin.append u a)=u := funext (Fin.append_left u a)
  have last : Fin.append u a (Fin.last t)=a 0 := Fin.append_right u a 0
  obtain ⟨ne,inside,eq⟩ := hu
  rw [last] at ne
  rw [head,last] at eq
  exact ⟨head ▸ inside,funext fun i ↦ (eq_div_iff ne).mpr ((mul_comm ..).trans (eq i))⟩

/-- On a mask avoiding the zero output, one scalar and a nonzero output
fibre of dimension at most one give incidence dimension at most two. -/
theorem singleEndpointIncidence_smallNonzeroFibres (E : Endpoint k n f t)
    (indep : LinearIndependent (Alg k) E.H)
    (small : ∀ y≠0,affineDim ((endpointNormalForms E indep).fiber y)≤1)
    (active : ∀ u∈E.normalOpen,(endpointNormalForms E indep).mapValue u≠0)
    {b : ℕ} (mask : complexity E.openSet b) (v : Vec (Alg k) f) :
    dimAtMost (singleEndpointIncidence E v) 2 := by
  apply singleEndpointIncidence_retainedFibres E indep (fun y ↦ ?_) mask v
  by_cases zero : y=0
  · subst y
    exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun u hu ↦ active u hu.1 hu.2))
  · exact dimAtMost_subset (fun _ hu ↦ hu.2) (dimAtMost_of_affineDim_le _ (small y zero))

/-- The cubic vanishes on the span of all conjugates of the geometric
free plane, even when more than two members are needed to span it. -/
theorem singleLine_endpointGaloisHull_zero (E : Endpoint k n f 4)
    (two : (2:Alg k)≠0) (indep : LinearIndependent (Alg k) E.H)
    (line : singleLine (endpointNormalForms E indep).base) :
    ∀ w∈endpointGaloisHull E,eval w (geometric E.F)=0 := by
  let M := endpointNormalForms E indep
  let N := endpointNormalProjection E
  let V (σ : Alg k ≃ₐ[k] Alg k) := geometricPlaneAction n σ (geometricEndpointFreePlane E)
  obtain ⟨U,dim,base⟩ := normalForms_singleLine_zeroFiber M line
  have level (u) : M.mapValue u=0 ↔ u∈U := Set.ext_iff.mp base u
  have projects (σ) : V σ≤U.comap N := fun z hz ↦
    (level _).mp (funext (endpointConjugate_normalZero E two σ z hz))
  have hull : endpointGaloisHull E≤U.comap N := iSup_le projects
  by_cases radial : ∃ p : Vec (Alg k) 4,∀ σ z,z∈V σ → N z∈(Alg k) ∙ p
  · obtain ⟨p,common⟩ := radial
    obtain ⟨σ,all⟩ := endpointConjugates_of_commonNormalLine E p common
    exact endpointGaloisHull_zero_of_twoConjugates E two σ all
  obtain ⟨σ,fail⟩ := not_forall.mp (not_exists.mp radial 0)
  obtain ⟨x,fail⟩ := not_forall.mp fail
  obtain ⟨hx,nonzero⟩ := not_imp.mp fail
  have nx : N x≠0 := fun zero ↦ nonzero (by rw [zero]; exact Submodule.zero_mem _)
  obtain ⟨τ,fail⟩ := not_forall.mp (not_exists.mp radial (N x))
  obtain ⟨y,fail⟩ := not_forall.mp fail
  obtain ⟨hy,out⟩ := not_imp.mp fail
  let W := V σ ⊔ V τ
  have within : W≤U.comap N := sup_le (projects σ) (projects τ)
  have xw : N x∈W.map N := Submodule.mem_map_of_mem (Submodule.mem_sup_left hx)
  have yw : N y∈W.map N := Submodule.mem_map_of_mem (Submodule.mem_sup_right hy)
  have larger : (Alg k) ∙ N x<W.map N := lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem ..).mpr xw)
    (fun eq ↦ out (eq ▸ yw))
  have sur : W.map N=U := Submodule.eq_of_le_of_finrank_le ((Submodule.map_le_iff_le_comap).mpr within) (by
    have rank := Submodule.finrank_lt_finrank_of_lt larger
    rw [finrank_span_singleton nx] at rank
    omega)
  have eqn {z} (hz : N z∈U) : eval z (geometric E.F)=eval (N z) E.G := by
    rw [E.eqn]
    change (E.frame z).1 ⬝ᵥ M.mapValue (N z)+_=_
    rw [(level _).mpr hz,dotProduct_zero,zero_add]
    rfl
  have laws (γ) : endpointPlaneLaws E (V γ) :=
    endpointPlaneLaws_conjugate E _ (geometricEndpointFreePlane_laws E) γ
  intro w hw
  have member : N w∈U := hull hw
  obtain ⟨u,hu,same⟩ := (sur.symm ▸ member : N w∈W.map N)
  rw [eqn member,←same,←eqn (within hu)]
  exact (endpointSumOfFreePlanes E _ _ (laws σ) (laws τ) two).1 _ hu

/-- On the actual odd finite field the masked single transform has norm
at most C q^(f+1) and vanishes outside codimension f-4. The constants
are selected before the field, the geometric frame and the character. -/
theorem singleLine_singleEndpoint (f b : ℕ) :
    ∃ (C : ℝ) (B : ℕ),∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (ψ : AddChar k ℂ) (indep : LinearIndependent (Alg k) E.H),
      ψ≠1 → ringChar k≠2 → complexity E.openSet b → singleLine (endpointNormalForms E indep).base →
      (∀ y≠0,affineDim ((endpointNormalForms E indep).fiber y)≤1) →
      (∀ u∈E.normalOpen,(endpointNormalForms E indep).mapValue u≠0) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S B ∧ codimAtLeast S (f-4) ∧
        ∀ l,‖singleFT ψ (centered E.F {x | geomGrid E.openSet x}) l‖≤C*residueSize k^(f+1) ∧
          (¬geomGrid S l → singleFT ψ (centered E.F {x | geomGrid E.openSet x}) l=0) := by
  obtain ⟨C,B,bound⟩ := fourNormalSingle_of_zeroGaloisHull f b
  refine ⟨C,B,?_⟩
  intro k _ _ E ψ indep hp odd mask line small active
  simp_rw [←singleEndpoint_original_eq_centeredFT E ψ hp]
  apply bound k E ψ hp odd mask (singleEndpointIncidence_smallNonzeroFibres E indep small active mask)
  apply singleLine_endpointGaloisHull_zero E _ indep line
  simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)

end DimensionGrowth
