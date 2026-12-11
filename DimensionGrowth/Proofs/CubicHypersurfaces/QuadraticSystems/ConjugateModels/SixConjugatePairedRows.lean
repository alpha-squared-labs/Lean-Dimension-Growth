/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointGaussBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlanePair
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpoints
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixNonopposite
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputFlagPolars
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! The first two paired Fourier rows use the actual twenty original
parameters. Five ternary derivatives from the intersection of two
conjugate planes bound the whole masked reduced dimension by three. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Outside a bounded-complexity set of codimension two in (h,l), the
original nonopposite transform costs at most C q^5. On every fibre of
dimension at most two it costs at most C q^6. Both bounds hold for
every splitting type and every bounded mask. -/
theorem sixQuaternary_pairLowRows (b : ℕ) :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 10 6 4),
      LinearIndependent (Alg k) E.H → ringChar k≠2 → complexity E.openSet b →
      ∃ S : Set (Vec (Alg k) 20),complexity S B ∧ codimAtLeast S 2 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l,
          (¬geomGrid S (Fin.append h l) → ‖E.original ψ h l true‖≤C*residueSize k^5) ∧
          (dimAtMost ((E.reduced h l true).domain 0) 2 → ‖E.original ψ h l true‖≤C*residueSize k^6) := by
  obtain ⟨C₁,pos,one⟩ := sixQuaternary_pairByDimension b 1
  obtain ⟨C₂,_,two⟩ := sixQuaternary_pairByDimension b 2
  obtain ⟨B,cover⟩ := largeFibreCover (4+6) (4+2) ((4+6)+(4+2)+(6+5)+1) 8 1
  refine ⟨max C₁ C₂,20+B,pos.trans_le (le_max_left ..),?_⟩
  intro k _ _ E indep odd mask
  let K := Alg k
  let ι := algebraMap k K
  let M := endpointNormalForms E indep
  obtain ⟨Y,cx,dy,large⟩ := cover K _ (fullEndpointFamily_complexity M) (fullEndpointFamily_dimension M)
  obtain ⟨P,sur,read⟩ := normalPair_parameterProjection E.frame
  let S := P ⁻¹' Y
  have cod : codimAtLeast Y 2 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost dy⟩
  refine ⟨S,complexity_linearPullback P cx,codimAtLeast_surjectivePreimage P sur cod,?_⟩
  intro ψ nt h l
  let h' := extendVec ι h
  let l' := extendVec ι l
  let p := (E.frame h').2
  let v := normalCovector E.frame l'
  let z := Fin.append p v
  have head : front z=p := funext (Fin.append_left p v)
  have tail : back z=v := funext (Fin.append_right p v)
  have pair : extendVec ι (Fin.append h l)=Fin.append h' l' := by
    funext i;cases i using Fin.addCases <;> simp [extendVec,h',l',-Fin.natAdd_eq_addNat]
  have proj : P (extendVec ι (Fin.append h l))=z := by
    rw [pair,read,show front (Fin.append h' l')=h' from funext (Fin.append_left h' l'),
      show back (Fin.append h' l')=l' from funext (Fin.append_right h' l')]
  constructor
  · intro outside
    have small : dimAtMost (fullEndpointFiber M p v) 1 := by
      by_contra big
      apply outside
      change P (extendVec ι (Fin.append h l))∈Y
      rw [proj]
      apply large
      change ¬dimAtMost {x | Fin.append z x∈fullEndpointFamily M} (1:ℕ)
      rwa [fullEndpointFamily_fibre,head,tail]
    have reduced : dimAtMost ((E.reduced h l true).domain 0) 1 := by
      apply dimAtMost_subset _ small
      intro w hw
      obtain ⟨s,_,_,eq⟩ := (pairedEndpoint_reduced_mem E h l w).1 hw
      change _*_ * (_+_)≠0 ∧ _ = -v
      refine ⟨?_,add_eq_zero_iff_eq_neg.mp eq⟩
      simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using s
    exact (one k E indep ψ h l nt odd mask reduced).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (Nat.cast_nonneg _) _))
  · intro dim
    exact (two k E indep ψ h l nt odd mask dim).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (Nat.cast_nonneg _) _))

private theorem fiveTernary_pairedProjection (E : Endpoint k 10 6 4)
    (P : Vec (Alg k) 4 →ₗ[Alg k] Vec (Alg k) 3) (sur : Function.Surjective P)
    (D : Vec (Alg k) 6 →ₗ[Alg k] Vec (Alg k) 5) (N : NormalForms (Alg k) 3 5)
    (out : ∀ x,D (fun i ↦ eval x (E.H i))=N.mapValue (P x))
    (nonzero : ∀ x∈E.normalOpen,N.mapValue (P x)≠0) (h l : Vec k 10) :
    dimAtMost ((E.reduced h l true).domain 0) 3 := by
  let K := Alg k
  let ι := algebraMap k K
  let p := (E.frame (extendVec ι h)).2
  let v := normalCovector E.frame (extendVec ι l)
  let L := (splitEndpointCoordinates K 3 2).symm.toLinearMap.comp
    ((P.prodMap (LinearMap.id (R:=K) (M:=Vec K 2))).comp (splitEndpointCoordinates K 4 2).toLinearMap)
  have read (x : Vec K (4+2)) : L x=Fin.append (P (front x)) (back x) := rfl
  have onto : Function.Surjective L := by
    intro z;obtain ⟨x,hx⟩ := sur (front z)
    refine ⟨Fin.append x (back z),?_⟩
    rw [read,show front (Fin.append x (back z))=x from funext (Fin.append_left x (back z)),
      show back (Fin.append x (back z))=back z from funext (Fin.append_right x (back z)),hx]
    exact Fin.append_castAdd_natAdd ..
  have rank : finrank K L.ker=1 := by
    have rk := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk;omega
  let S := twoEndpointFiber N (P p) (D v)
  have small : dimAtMost S 2 := fiveTernary_twoEndpoint_dimension N (by decide) _ _
  have subset : (E.reduced h l true).domain 0⊆L ⁻¹' S := by
    intro z hz
    obtain ⟨s,first,last,coeff⟩ := (pairedEndpoint_reduced_mem E h l z).1 hz
    have eq := congrArg D (add_eq_zero_iff_eq_neg.mp coeff)
    have linear : back z 0 • N.mapValue (P (front z))+back z 1 • N.mapValue (P (front z)+P p)= -D v := by
      change D (back z 0 • (fun i ↦ eval (front z) (E.H i))+back z 1 • (fun i ↦ eval (front z+p) (E.H i)))=D (-v) at eq
      rwa [map_add,map_smul,map_smul,out,out,map_add,map_neg] at eq
    have s0 : back z 0*back z 1*(back z 0+back z 1)≠0 := by
      simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using s
    have nx := nonzero _ first
    have ny : N.mapValue (P (front z)+P p)≠0 := by rw [←map_add];exact nonzero _ last
    change L z∈twoEndpointFiber N (P p) (D v)
    let w : Vec K (3+2) := L z
    have head : front w=P (front z) := funext fun i ↦ Fin.append_left _ _ i
    have tail : back w=back z := funext fun i ↦ Fin.append_right _ _ i
    change back w 0*back w 1*(back w 0+back w 1)≠0 ∧ N.mapValue (front w)≠0 ∧
      N.mapValue (front w+P p)≠0 ∧ back w 0 • N.mapValue (front w)+back w 1 • N.mapValue (front w+P p)= -D v
    rw [head,tail]
    exact ⟨s0,nx,ny,linear⟩
  apply dimAtMost_of_affineDim_le _ ((affineDim_mono subset).trans ?_)
  rw [affineDim_surjection_preimage L onto,rank]
  exact (add_le_add_left (affineDim_le_of_dimAtMost small) _).trans (by decide)

/-- Five polars on a given ground-field quotient bound the dimension
of the reduced fibre of the specified mask. The free six-plane need
only be contained in the kernel after scalar extension, so this
statement also applies at a prime where the two planes split. -/
theorem sixQuaternary_polarPairDimension (E : Endpoint k 10 6 4)
    (π : Vec k 10 →ₗ[k] Vec k 3) (u : Fin 5 → Vec k 10) (N : NormalForms k 3 5)
    (onto : Function.Surjective π)
    (block : geometricEndpointFreePlane E≤baseSpace π.ker)
    (free : ∀ i,extendVec (algebraMap k (Alg k)) (u i)∈geometricEndpointFreePlane E)
    (pol : ∀ i,polar E.F (u i)=linearPullback π (N.outputs i))
    (mask : E.openSet={x | ∃ i,eval x (geometric (polar E.F (u i)))≠0}) :
    ∀ h l,dimAtMost ((E.reduced h l true).domain 0) 3 := by
  let K := Alg k
  let ι := algebraMap k K
  let T := (π.toMatrix'.map ι).mulVecLin
  let P := T.comp (E.frame.symm.toLinearMap.comp (LinearMap.inr K (Vec K 6) (Vec K 4)))
  have extended (x) : T (extendVec ι x)=extendVec ι (π x) := geometricQuotient_extendVec π x
  have kills : baseSpace π.ker≤T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change T (extendVec ι x)=0
    rw [extended,show π x=0 from hx]
    exact funext fun _ ↦ map_zero ι
  have factor (x) : T x=P (E.frame x).2 := by
    let a := (E.frame x).1
    let y := (E.frame x).2
    have vanish : T (E.frame.symm (a,0))=0 := by
      apply block.trans kills
      change (E.frame (E.frame.symm (a,0))).2=0;rw [E.frame.apply_symm_apply]
    have split : x=E.frame.symm (a,0)+E.frame.symm (0,y) := by
      rw [←map_add];simp [a,y]
    calc T x=T (E.frame.symm (a,0)+E.frame.symm (0,y)) := congrArg T split
         _=P y := by rw [map_add,vanish,zero_add];rfl
  have psur : Function.Surjective P := by
    intro y;obtain ⟨x,hx⟩ := geometricQuotient_surjective π onto y
    exact ⟨(E.frame x).2,(factor x).symm.trans hx⟩
  let d (i : Fin 5) := (E.frame (extendVec ι (u i))).1
  let C : Vec K 6 →ₗ[K] Vec K 5 := LinearMap.pi fun i ↦ dotProductEquiv K (Fin 6) (d i)
  have derivative (i) (x) : eval x (geometric (polar E.F (u i)))=N.geometricModel.mapValue (T x) i := by
    rw [pol i];exact geometricPullback_value π T extended _ x
  have outs (y) : C (fun i ↦ eval y (E.H i))=N.geometricModel.mapValue (P y) := by
    funext i
    let x := E.frame.symm (0,y)
    have eq := (endpointFreeSlope_polar E (extendVec ι (u i)) (free i) x).symm
    rw [←extendPolar,derivative] at eq
    change (fun j ↦ eval (E.frame x).2 (E.H j)) ⬝ᵥ d i = _ at eq
    rw [show E.frame x=(0,y) from E.frame.apply_symm_apply _,dotProduct_comm] at eq
    exact eq
  have normal (x) (hx : x∈E.normalOpen) : N.geometricModel.mapValue (P x)≠0 := by
    let y := E.frame.symm (0,x)
    have mem : y∈E.openSet := by rw [E.open_eq,show E.frame y=(0,x) from E.frame.apply_symm_apply _];exact hx
    rw [mask] at mem
    obtain ⟨i,ne⟩ := mem
    rw [derivative] at ne
    exact fun zero ↦ ne (congrFun zero i)
  exact fiveTernary_pairedProjection E P psur C N.geometricModel outs normal

/-- A moving pair supplies a mask with geometric reduced dimension at
most three at every original displacement and frequency. Its domain
projects to the masked pair incidence of five ternary quadrics; the
kernel of that projection has one dimension. -/
theorem sixQuaternary_movingPairDimension [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (moved : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    ∃ A : Endpoint k 10 6 4,A.F=E.F ∧ A.frame=E.frame ∧ A.H=E.H ∧ A.G=E.G ∧
      complexity A.openSet 10 ∧ codimAtLeast A.openSetᶜ 2 ∧
      (∀ z∈A.normalOpen,(fun i ↦ eval z (A.H i))≠0) ∧ ∀ h l,dimAtMost ((A.reduced h l true).domain 0) 3 := by
  let K := Alg k
  let ι := algebraMap k K
  obtain ⟨σ,I,D,π,u,N,_,hi,hd,_,_,onto,ker,span,pol,_,cod⟩ := sixQuaternary_movingPolars E indep gen moved
  have free (i) : extendVec ι (u i)∈geometricEndpointFreePlane E := by
    have ui : u i∈I := span ▸ Submodule.subset_span (Set.mem_range_self i)
    exact (hi ▸ (show extendVec ι (u i)∈baseSpace I from Submodule.subset_span ⟨_,ui,rfl⟩)).1
  obtain ⟨A,eq,fr,hs,gr,mask,cx,nz⟩ := sixQuaternary_polarEndpointMask E u free
  have cut : A.openSetᶜ={x : Vec K 10 | ∀ i,eval x (geometric (polar E.F (u i)))=0} := by
    ext x;rw [mask]
    change (¬∃ i,eval x (geometric (polar E.F (u i)))≠0) ↔ ∀ i,eval x (geometric (polar E.F (u i)))=0
    simp
  have sf : geometricEndpointFreePlane A=geometricEndpointFreePlane E := congrArg
    (fun L : Vec K 10 ≃ₗ[K] Vec K 6 × Vec K 4 ↦ ((LinearMap.snd K _ _).comp L.toLinearMap).ker) fr
  refine ⟨A,eq,fr,hs,gr,cx,cut ▸ cod,fun z hz ↦ hs ▸ nz z hz,?_⟩
  apply sixQuaternary_polarPairDimension A π u N onto
  · rw [sf,ker,hd];exact le_sup_left
  · rw [sf];exact free
  · rw [eq];exact pol
  · rw [eq];exact mask

/-- The part above the q^6 bound is supported on a set of codimension
at least five. Both the set and its complexity are measured on the
twenty displacement-frequency coordinates in which the sum is taken. -/
theorem sixQuaternary_pairHighSupport (b : ℕ) :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 10 6 4)
      (indep : LinearIndependent (Alg k) E.H),(endpointNormalForms E indep).genericallyFinite →
      ringChar k≠2 → complexity E.openSet b → (∀ x∈E.normalOpen,(fun i ↦ eval x (E.H i))≠0) →
      ∃ S : Set (Vec (Alg k) 20),complexity S B ∧ codimAtLeast S 5 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l,¬geomGrid S (Fin.append h l) →
          ‖E.original ψ h l true‖≤C*residueSize k^6 := by
  obtain ⟨A,fam⟩ := twoEndpointFamily_complexity 4 6
  obtain ⟨B,strat⟩ := largeFibreLocus_complexity (4+6) (4+2) A 2
  obtain ⟨C,pos,two⟩ := sixQuaternary_pairByDimension b 2
  refine ⟨C,20+B,pos,?_⟩
  intro k _ _ E indep gen odd mask avoid
  let K := Alg k
  let ι := algebraMap k K
  let M := endpointNormalForms E indep
  let Y := largeFibreLocus (twoEndpointFamily M) 2
  let Z := {z : Vec K (4+6) | (zeroCentreEndpointFiber M (front z) (back z)).Nonempty}
  let T := {z : Vec K (4+6) | affineDim (nonzeroCentreEndpointFiber M (front z) (back z))=3}
  have fibres (w : Vec K 6) (nz : w≠0) : affineDim (M.fiber w)≤1 := by
    rcases M.base.finite_or_infinite with fin|inf
    · exact affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M fin w)
    exact affineDim_le_of_dimAtMost (sixQuaternary_infiniteBase_nonzeroFibre M inf w nz)
  have cap {S : Set (Vec K 10)} (cod : codimAtLeast S 5) : dimAtMost S 5 := by
    rcases cod with empty|⟨_,limit⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ limit
  have low := dimAtMost_union (S:=T) (T:=Z) (cap (quaternaryCentre_codim M gen fibres)) (cap (zeroCentre_occurrence_codim M))
  have ydim : dimAtMost Y 5 := by
    apply dimAtMost_subset _ low
    intro z big
    by_cases zero : z∈Z
    · exact Or.inr zero
    apply Or.inl
    let X := nonzeroCentreEndpointFiber M (front z) (back z)
    have eq : twoEndpointFiber M (front z) (back z)=X := by
      rw [twoEndpointFiber_splitCentre,Set.not_nonempty_iff_eq_empty.mp zero,Set.union_empty]
    change ¬dimAtMost {x | Fin.append z x∈twoEndpointFamily M} (2:ℕ) at big
    rw [endpointFamily_fibre,eq] at big
    rcases quaternaryNonzeroCentre_dimension M fibres (front z) (back z) with empty|⟨s,ds,upper⟩
    · exact (big (Or.inl empty)).elim
    have three : s=3 := by by_contra ne;exact big (Or.inr ⟨s,ds,by omega⟩)
    change affineDim (nonzeroCentreEndpointFiber M (front z) (back z))=3
    norm_num [ds,three]
  obtain ⟨P,sur,read⟩ := normalPair_parameterProjection E.frame
  refine ⟨P ⁻¹' Y,complexity_linearPullback P (strat K _ (fam K M)),
    codimAtLeast_surjectivePreimage P sur (Or.inr ⟨by decide,affineDim_le_of_dimAtMost ydim⟩),?_⟩
  intro ψ nt h l outside
  let p := (E.frame (extendVec ι h)).2
  let v := normalCovector E.frame (extendVec ι l)
  let z := Fin.append p v
  have small : dimAtMost (twoEndpointFiber M p v) 2 := by
    by_contra big
    apply outside
    have pair : extendVec ι (Fin.append h l)=Fin.append (extendVec ι h) (extendVec ι l) := by
      funext i;cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
    change P (extendVec ι (Fin.append h l))∈Y
    rw [pair,read,show front (Fin.append (extendVec ι h) (extendVec ι l))=extendVec ι h from funext (Fin.append_left _ _),
      show back (Fin.append (extendVec ι h) (extendVec ι l))=extendVec ι l from funext (Fin.append_right _ _)]
    change ¬dimAtMost {x | Fin.append z x∈twoEndpointFamily M} (2:ℕ)
    rwa [endpointFamily_fibre,show front z=p from funext (Fin.append_left p v),show back z=v from funext (Fin.append_right p v)]
  apply (two k E indep ψ h l nt odd mask _).1
  apply dimAtMost_subset _ small
  intro z hz
  obtain ⟨sr,op,op',eq⟩ := (pairedEndpoint_reduced_mem E h l z).1 hz
  have scal : back z 0*back z 1*(back z 0+back z 1)≠0 := by
    simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using sr
  exact ⟨scal,avoid _ op,avoid _ op',add_eq_zero_iff_eq_neg.mp eq⟩

/-- The q^5, q^6 and q^7 bounds on the same prescribed mask and
the same original parameter space, with respective exceptional
codimensions two and five for the first two bounds. -/
theorem sixQuaternary_pairBounds (b : ℕ) :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 10 6 4)
      (indep : LinearIndependent (Alg k) E.H),(endpointNormalForms E indep).genericallyFinite →
      ringChar k≠2 → complexity E.openSet b → (∀ x∈E.normalOpen,(fun i ↦ eval x (E.H i))≠0) →
      (∀ h l,dimAtMost ((E.reduced h l true).domain 0) 3) →
      ∃ S₂ S₅ : Set (Vec (Alg k) 20),complexity S₂ B ∧ codimAtLeast S₂ 2 ∧ complexity S₅ B ∧ codimAtLeast S₅ 5 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l,(¬geomGrid S₂ (Fin.append h l) → ‖E.original ψ h l true‖≤C*residueSize k^5) ∧
        (¬geomGrid S₅ (Fin.append h l) → ‖E.original ψ h l true‖≤C*residueSize k^6) ∧
        ‖E.original ψ h l true‖≤C*residueSize k^7 := by
  obtain ⟨a,u,pos,first⟩ := sixQuaternary_pairLowRows b
  obtain ⟨c,v,_,second⟩ := sixQuaternary_pairHighSupport b
  obtain ⟨d,_,last⟩ := sixQuaternary_pairByDimension b 3
  let C := max a (max c d)
  refine ⟨C,max u v,pos.trans_le (le_max_left ..),?_⟩
  intro k _ _ E indep gen odd mask nz dim
  obtain ⟨S,cx,co,b₁⟩ := first k E indep odd mask
  obtain ⟨T,cy,ct,b₂⟩ := second k E indep gen odd mask nz
  refine ⟨S,T,cx.enlarge (le_max_left ..),co,cy.enlarge (le_max_right ..),ct,?_⟩
  intro ψ nt h l
  have weaken {A : ℝ} {j : ℕ} (le : A≤C) : A*residueSize k^j≤C*residueSize k^j :=
    mul_le_mul_of_nonneg_right le (pow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨fun outside ↦ ((b₁ ψ nt h l).1 outside).trans (weaken (le_max_left ..)),
    fun outside ↦ (b₂ ψ nt h l outside).trans (weaken ((le_max_left c d).trans (le_max_right ..))),?_⟩
  exact (last k E indep ψ h l nt odd mask (dim h l)).1.trans (weaken ((le_max_right c d).trans (le_max_right ..)))

/-- The actual two-endpoint bounds for every nontrivial two-member
orbit, with all choices of endpoint and exceptional sets made before
the additive character and the displacement or frequency. -/
theorem sixQuaternary_movingPairBounds :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 10 6 4)
      (indep : LinearIndependent (Alg k) E.H),(endpointNormalForms E indep).genericallyFinite → ringChar k≠2 →
      (∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) →
      ∃ (A : Endpoint k 10 6 4) (S₂ S₅ : Set (Vec (Alg k) 20)),
        A.F=E.F ∧ A.frame=E.frame ∧ A.H=E.H ∧ A.G=E.G ∧ complexity A.openSet 10 ∧ codimAtLeast A.openSetᶜ 2 ∧
        complexity S₂ B ∧ codimAtLeast S₂ 2 ∧ complexity S₅ B ∧ codimAtLeast S₅ 5 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l,(¬geomGrid S₂ (Fin.append h l) → ‖A.original ψ h l true‖≤C*residueSize k^5) ∧
          (¬geomGrid S₅ (Fin.append h l) → ‖A.original ψ h l true‖≤C*residueSize k^6) ∧
          ‖A.original ψ h l true‖≤C*residueSize k^7 := by
  obtain ⟨C,B,pos,bounds⟩ := sixQuaternary_pairBounds 10
  refine ⟨C,B,pos,?_⟩
  intro k _ _ E indep gen odd moved
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨A,form,frame,out,res,mask,cut,nz,dim⟩ := sixQuaternary_movingPairDimension E indep gen moved
  have ai : LinearIndependent (Alg k) A.H := out ▸ indep
  have same : endpointNormalForms A ai=endpointNormalForms E indep := by
    unfold endpointNormalForms;congr
  obtain ⟨S,T,cx,cd,cy,dc,all⟩ := bounds k A ai (same ▸ gen) odd mask nz dim
  exact ⟨A,S,T,form,frame,out,res,mask,cut,cx,cd,cy,dc,all⟩

end DimensionGrowth
