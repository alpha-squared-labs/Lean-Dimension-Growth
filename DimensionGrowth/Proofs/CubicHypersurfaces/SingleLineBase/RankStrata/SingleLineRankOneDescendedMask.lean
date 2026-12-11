/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneMaskOrbit
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointGaloisHull
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! The geometric hyperplane orbit gives a uniformly bounded open on
the original coordinates. Its points over k are exactly those kept by
the chosen geometric test x≠0, and it factors through the same normals. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineRankOneQuadric
variable {k : Type} [Field k] {n : ℕ}

/-- The actual ground-field mask tested at both endpoints. -/
def originalMask (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) 4 × Vec (Alg k) 4) :
    Set (Vec k n) := {x | (L (extendVec (algebraMap k (Alg k)) x)).2 1≠0}

theorem descendedMask (n : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] (F : Poly k n)
    (_hom : F.IsHomogeneous 3) (_cod : singularCodim F 3) (G : Poly (Alg k) 4)
    (hg : G.IsHomogeneous 3) (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) 4 × Vec (Alg k) 4)
    (_sur : Function.Surjective L)
    (_ : ∀ x,eval x (geometric F)=dot (L x).1 ((normal G hg).mapValue (L x).2)+eval (L x).2 G),
    let K := Alg k
    let N := (LinearMap.snd K (Vec K 4) (Vec K 4)).comp L
    let P := ((LinearMap.proj (R:=K) (φ:=fun _ : Fin 4 ↦ K) 1).comp N).ker
    ∃ (O : Set (Vec K n)) (U : Set (Vec K 4)),admissibleOpen P O b ∧ O=N ⁻¹' U ∧
      U⊆{t | t 1≠0} ∧ complexity U (4+b) ∧ {x | geomGrid O x}=originalMask L := by
  classical
  let d := n+(3*2^n)*(n+(n+1)+1)
  obtain ⟨b,compl⟩ := constructibleComplement_bound n d
  let price := max b (3*2^n)
  refine ⟨price,?_⟩
  intro k _ F hom cod G hg L sur form K N P
  obtain ⟨planes,card,orbit,props⟩ := maskOrbit F hom cod G hg L sur form
  let index := (Fintype.equivFin planes).symm
  let W (i : Fin (Fintype.card planes)) : Set (Vec K n) := (index i).val
  let Z := ⋃ i,W i
  have member (x) : x∈Z ↔ ∃ U∈planes,x∈U := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨(index i).val,(index i).property,hi⟩
    · rintro ⟨U,hU,hx⟩
      obtain ⟨i,hi⟩ := index.surjective ⟨U,hU⟩
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      change x∈(index i).val
      rw [hi]
      exact hx
  have cZ : complexity Z d := by
    apply (complexity_iUnion_fin W (fun i ↦ quadricZeroCentre_linearSpace_complexity (index i).val)).enlarge
    change n+Fintype.card planes*(n+(n+1)+1)≤n+(3*2^n)*(n+(n+1)+1)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using card)) _
  have openComplex := compl K Z cZ
  have self : P∈planes := (orbit P).mpr ⟨AlgEquiv.refl,SetLike.coe_injective (Set.image_id _)⟩
  have forward (σ : K ≃ₐ[k] K) (x) (hx : x∈Z) : extendVec σ.toRingHom x∈Z := by
    obtain ⟨U,hU,mem⟩ := (member x).mp hx
    obtain ⟨τ,rfl⟩ := (orbit U).mp hU
    exact (member _).mpr ⟨_,(orbit _).mpr ⟨τ.trans σ,(endpointAction_comp P σ τ).symm⟩,⟨x,mem,rfl⟩⟩
  have stable (σ : K ≃ₐ[k] K) (x : Vec K n) : extendVec σ.toRingHom x∈Z ↔ x∈Z := by
    refine ⟨fun hx ↦ ?_,forward σ x⟩
    have h := forward σ.symm _ hx
    simpa only [show extendVec σ.symm.toRingHom (extendVec σ.toRingHom x)=x from funext fun i ↦ σ.symm_apply_apply _] using h
  have adm : admissibleOpen P Zᶜ price := by
    refine ⟨openComplex.enlarge (le_max_left ..),planes.toList,by simpa using self,?_,?_,?_,?_⟩
    · rw [Finset.length_toList]
      exact card.trans (le_max_right b _)
    · intro V hv
      exact (props V (by simpa using hv)).1
    · ext x
      change x∉Z ↔ _
      simp [member]
    · intro σ x
      exact not_congr (stable σ x)
  have onto : Function.Surjective N := Prod.snd_surjective.comp sur
  obtain ⟨lift,right⟩ := N.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have read (u) : N (lift u)=u := DFunLike.congr_fun right u
  have factor (x) : x∈Z ↔ lift (N x)∈Z := by
    have inside (U) (hU : U∈planes) : x-lift (N x)∈U := (props U hU).2.1 (show N (x-lift (N x))=0 from by
      rw [map_sub,show N (lift (N x))=N x from read _,sub_self])
    constructor
    · intro h;obtain ⟨U,hU,hx⟩ := (member x).mp h
      exact (member _).mpr ⟨U,hU,by simpa using U.sub_mem hx (inside U hU)⟩
    · intro h;obtain ⟨U,hU,hx⟩ := (member _).mp h
      exact (member _).mpr ⟨U,hU,by simpa using U.add_mem (inside U hU) hx⟩
  refine ⟨Zᶜ,lift ⁻¹' Zᶜ,adm,Set.ext (fun x ↦ not_congr (factor x)),?_,
    complexity_linearPullback lift (openComplex.enlarge (le_max_left ..)),?_⟩
  · intro u hu z
    apply hu
    apply (member _).mpr
    refine ⟨P,self,?_⟩
    change N (lift u) 1=0
    rw [read,z]
  · ext x
    let v := extendVec (algebraMap k K) x
    change v∉Z ↔ v∉P
    apply not_congr
    constructor
    · intro hz
      obtain ⟨V,hV,hv⟩ := (member _).mp hz
      obtain ⟨σ,rfl⟩ := (orbit V).mp hV
      obtain ⟨w,hw,eq⟩ := hv
      have fixed (i : Fin n) : σ (w i)=σ (v i) := (congrFun eq i).trans (σ.commutes (x i)).symm
      have same : w=v := funext fun i ↦ σ.injective (fixed i)
      exact same ▸ hw
    · exact fun hv ↦ (member _).mpr ⟨P,self,hv⟩

/-- The descended orbit open as an actual endpoint family on the eight
effective coordinates. The rational grid still uses exactly x≠0 in the
given geometric frame. -/
theorem geometricEndpoint : ∃ b : ℕ,∀ (k : Type) [Field k] (F : Poly k 8)
    (_hom : F.IsHomogeneous 3) (_cod : singularCodim F 3)
    (G : Poly (Alg k) 4) (hg : G.IsHomogeneous 3)
    (e : Vec (Alg k) 8 ≃ₗ[Alg k] Vec (Alg k) 4 × Vec (Alg k) 4)
    (_ : ∀ x,eval x (geometric F)=dot (e x).1 ((normal G hg).mapValue (e x).2)+eval (e x).2 G),
    ∃ E : Endpoint k 8 4 4,E.F=F ∧ E.frame=e ∧ E.H=forms (Alg k) ∧ E.G=G ∧
      E.normalOpen⊆{u | u 1≠0} ∧ complexity E.openSet b ∧ complexity E.normalOpen (4+b) ∧
      {x | geomGrid E.openSet x}=originalMask e.toLinearMap := by
  obtain ⟨b,build⟩ := descendedMask 8
  refine ⟨b,?_⟩
  intro k _ F hom cod G hg e form
  obtain ⟨O,U,adm,eq,sub,cx,grid⟩ := build k F hom cod G hg e.toLinearMap e.surjective form
  obtain ⟨size,_,_,_,_,_,stable⟩ := adm
  let E : Endpoint k 8 4 4 := ⟨F,O,U,e,forms _,(normal G hg).quadratic,G,hg,
    fun x ↦ eq ▸ Iff.rfl,stable,form⟩
  exact ⟨E,rfl,rfl,rfl,rfl,sub,size,cx,grid⟩

end DimensionGrowth.SingleLineRankOneQuadric
