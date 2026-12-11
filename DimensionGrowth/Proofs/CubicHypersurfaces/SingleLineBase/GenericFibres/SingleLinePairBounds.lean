/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointGaussBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! Nonopposite transforms of the original nonsplit mask, organized by
the dimension of the geometric fibre of the two nonzero endpoints. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {f n : ℕ}

theorem singleLine_pairedDomain_subset (E : Endpoint k n f 4) (indep : LinearIndependent (Alg k) E.H)
    (active : ∀ x∈E.normalOpen,(endpointNormalForms E indep).mapValue x≠0) (h l : Vec k n) :
    (E.reduced h l true).domain 0 ⊆ twoEndpointFiber (endpointNormalForms E indep)
      (E.frame (extendVec (algebraMap k (Alg k)) h)).2 (normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)) := by
  intro s hs
  obtain ⟨scale,left,right,coeff⟩ := (pairedEndpoint_reduced_mem E h l s).mp hs
  refine ⟨?_,active _ left,active _ right,add_eq_zero_iff_eq_neg.mp coeff⟩
  simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using scale

/-- The normalized original finite-field transform is bounded by the
geometric reduced dimension d and vanishes if the reduced fibre is empty. -/
theorem singleLine_pairByDimension (f b d : ℕ) (twoFree : 2≤f) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (indep : LinearIndependent (Alg k) E.H),singleLine (endpointNormalForms E indep).base →
      ∀ (ψ : AddChar k ℂ) (h l : Vec k (f+4)),ψ≠1 → ringChar k≠2 → complexity E.openSet b →
      dimAtMost ((E.reduced h l true).domain 0) d → ‖E.original ψ h l true‖≤C*residueSize k^(f-2+d) ∧
        ((E.reduced h l true).domain 0=∅ → E.original ψ h l true=0) := by
  obtain ⟨C,pos,bound⟩ := quaternary_pairByDimension_of_hullZero f b d twoFree
  refine ⟨C,pos,?_⟩
  intro k _ _ E indep line ψ h l nt odd mask dim
  have two : (2:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
  exact bound k E indep (singleLine_endpointGaloisHull_zero E two indep line) ψ h l nt odd mask dim

/-- The actual pair transform has three elementary bounds. The loci for
dimensions two and three have codimensions f-4 and f-1 in the original
joint parameters, even if the chosen normal frame is geometric. -/
theorem singleLine_pairDimensionBounds (f b : ℕ) (fourFree : 4≤f) :
    ∃ (B : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (indep : LinearIndependent (Alg k) E.H),
      let M := endpointNormalForms E indep
      singleLine M.base → M.genericallyFinite → (∀ y≠0,affineDim (M.fiber y)≤1) →
      (∀ x∈E.normalOpen,M.mapValue x≠0) → ringChar k≠2 → complexity E.openSet b →
      ∃ Z₂ Z₃ : Set (Vec (Alg k) ((f+4)+(f+4))),
        complexity Z₂ B ∧ complexity Z₃ B ∧ codimAtLeast Z₂ (f-4) ∧ codimAtLeast Z₃ (f-1) ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l : Vec k (f+4),
          ‖E.original ψ h l true‖≤C*residueSize k^(f+1) ∧
          (¬geomGrid Z₃ (Fin.append h l) → ‖E.original ψ h l true‖≤C*residueSize k^f) ∧
          (¬geomGrid (Z₂∪Z₃) (Fin.append h l) → ‖E.original ψ h l true‖≤C*residueSize k^(f-1)) := by
  have twoFree : 2≤f := by omega
  obtain ⟨b₂,complex₂⟩ := twoEndpointStratum_complexity 4 f 2
  obtain ⟨b₃,complex₃⟩ := twoEndpointStratum_complexity 4 f 3
  obtain ⟨C₁,pos₁,bound₁⟩ := singleLine_pairByDimension f b 1 twoFree
  obtain ⟨C₂,pos₂,bound₂⟩ := singleLine_pairByDimension f b 2 twoFree
  obtain ⟨C₃,pos₃,bound₃⟩ := singleLine_pairByDimension f b 3 twoFree
  let C := max C₁ (max C₂ C₃)
  refine ⟨(f+4)+(f+4)+max b₂ b₃,C,pos₁.trans_le (le_max_left ..),?_⟩
  intro k _ _ E indep M line gen small active odd mask
  let K := Alg k
  let e := normalPair_twistFrame E.frame
  let head := LinearMap.funLeft K K (Fin.castAdd (f+4) : Fin (4+f) → Fin ((4+f)+(f+4)))
  let L := head.comp e.toLinearMap
  have onto : Function.Surjective L := (LinearMap.funLeft_surjective_of_injective K K _ (Fin.castAdd_injective _ _)).comp e.surjective
  let S := twoEndpointStratum M
  have cod₂ : codimAtLeast (S 2) (f-4) := by
    refine Or.inr ⟨by omega,?_⟩
    apply (affineDim_mono (show S 2⊆{z : Vec K (4+f) | 2≤affineDim (twoEndpointFiber M (front z) (back z))} from
      fun _ h ↦ (show affineDim _=2 from h.2).ge)).trans
    exact (affineDim_le_of_dimAtMost (d:=8) (quaternaryEndpoints_largeFibres_dimension M)).trans
      (by exact_mod_cast (show 8≤4+f-(f-4) by omega))
  have cod₃ : codimAtLeast (S 3) (f-1) := by
    have sub : S 3⊆{z : Vec K (4+f) | affineDim (twoEndpointFiber M (front z) (back z))=3} := fun _ h ↦ h.2
    rcases quaternaryEndpoints_threeDimensional_codim M gen small with empty | ⟨cap,dim⟩
    · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
    exact Or.inr ⟨cap,(affineDim_mono sub).trans dim⟩
  refine ⟨L ⁻¹' S 2,L ⁻¹' S 3,complexity_linearPullback L ((complex₂ K M).enlarge (le_max_left ..)),
    complexity_linearPullback L ((complex₃ K M).enlarge (le_max_right ..)),
    codimAtLeast_surjectivePreimage L onto cod₂,codimAtLeast_surjectivePreimage L onto cod₃,?_⟩
  intro ψ nt h l
  let ι := algebraMap k K
  let p := (E.frame (extendVec ι h)).2
  let v := normalCovector E.frame (extendVec ι l)
  let X := twoEndpointFiber M p v
  have frame : L (extendVec ι (Fin.append h l))=Fin.append p v := by
    have split : extendVec ι (Fin.append h l)=Fin.append (extendVec ι h) (extendVec ι l) := by
      funext j;cases j using Fin.addCases <;> simp only [extendVec,Fin.append_left,Fin.append_right]
    change front (normalPair_twistFrame E.frame _)=_
    rw [split,normalPair_twistFrame_apply,show front (Fin.append (extendVec ι h) (extendVec ι l))=extendVec ι h from
      funext (Fin.append_left _ _),show back (Fin.append (extendVec ι h) (extendVec ι l))=extendVec ι l from
      funext (Fin.append_right _ _)]
    exact funext (Fin.append_left _ _)
  have hit {d : ℕ} (ne : X.Nonempty) (dim : affineDim X=d) : geomGrid (L ⁻¹' S d) (Fin.append h l) := by
    change L (extendVec ι (Fin.append h l))∈S d
    rw [frame]
    change (twoEndpointFiber M (front _) (back _)).Nonempty ∧ _
    simpa only [show front (Fin.append p v)=p from funext (Fin.append_left _ _),
      show back (Fin.append p v)=v from funext (Fin.append_right _ _)] using And.intro ne dim
  have sub := singleLine_pairedDomain_subset E indep active h l
  have dim : dimAtMost X (3:ℕ) := (quaternaryEndpoints_singleLine M line small p v).1
  have applyBound {d i : ℕ} {c : ℝ} (le : c≤C) (exp : f-2+d=i)
      (amp : dimAtMost ((E.reduced h l true).domain 0) d →
        ‖E.original ψ h l true‖≤c*residueSize k^(f-2+d) ∧ ((E.reduced h l true).domain 0=∅ → E.original ψ h l true=0)) (smallDim : dimAtMost X d) :
      ‖E.original ψ h l true‖≤C*residueSize k^i := by
    rw [←exp]
    exact (amp (dimAtMost_subset sub smallDim)).1.trans (mul_le_mul_of_nonneg_right le
      (pow_nonneg (Nat.cast_nonneg (Fintype.card k)) _))
  refine ⟨applyBound ((le_max_right ..).trans (le_max_right ..)) (by omega) (bound₃ k E indep line ψ h l nt odd mask) dim,?_,?_⟩
  · intro off
    apply applyBound ((le_max_left ..).trans (le_max_right ..)) (by omega) (bound₂ k E indep line ψ h l nt odd mask)
    rcases dim with empty | ⟨r,eq,cap⟩
    · exact Or.inl empty
    rcases X.eq_empty_or_nonempty with empty | ne
    · exact Or.inl empty
    have nr : r≠3 := fun eqr ↦ off (hit ne (eqr ▸ eq))
    exact Or.inr ⟨r,eq,by omega⟩
  · intro off
    apply applyBound (le_max_left ..) (by omega) (bound₁ k E indep line ψ h l nt odd mask)
    rcases dim with empty | ⟨r,eq,cap⟩
    · exact Or.inl empty
    rcases X.eq_empty_or_nonempty with empty | ne
    · exact Or.inl empty
    have n₂ : r≠2 := fun eqr ↦ off (Or.inl (hit ne (eqr ▸ eq)))
    have n₃ : r≠3 := fun eqr ↦ off (Or.inr (hit ne (eqr ▸ eq)))
    exact Or.inr ⟨r,eq,by omega⟩

end DimensionGrowth
