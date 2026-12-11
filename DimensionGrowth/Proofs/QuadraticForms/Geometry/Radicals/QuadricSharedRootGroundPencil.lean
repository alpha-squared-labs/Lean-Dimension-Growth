/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootGroundPair
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPencilRestrictedRanks
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeQuadraticEvaluation
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames

/-! On the descended codimension-two space the shared-root model is a
pencil with a rank-two member. Its zero set on the residue field is
exactly its radical, and the hyperplane mask is one binary coordinate. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem quadraticKernel_of_linearZeroSet {k : Type} [Field k] [NeZero (2:k)] {m : ℕ}
    (M : Mat k m) (sym : M.IsSymm) (D : Submodule k (Vec k m))
    (zero : ∀ x,quad M x=0 ↔ x∈D) : M.mulVecLin.ker=D := by
  ext x
  constructor
  · intro hx
    exact (zero x).mp (by change x ⬝ᵥ M *ᵥ x=0;rw [show M *ᵥ x=0 from hx,dotProduct_zero])
  intro hx
  have q := (zero x).mpr hx
  have ortho (u : Vec k m) : dot (M *ᵥ x) u=0 := by
    by_cases hu : u∈D
    · have inc := quad_translate M sym u x 1
      rw [one_smul,(zero _).mpr (D.add_mem hu hx),(zero _).mpr hu,q] at inc
      exact (mul_eq_zero.mp (by linear_combination -inc : 2*dot (M *ᵥ x) u=0)).resolve_left (NeZero.ne (2:k))
    by_contra nonzero
    let c := -quad M u/(2*dot (M *ᵥ x) u)
    have hit : quad M (u+c • x)=0 := by
      rw [quad_translate M sym,q,mul_zero,add_zero]
      dsimp [c]
      field_simp [NeZero.ne (2:k),nonzero]
      ring
    exact hu ((add_sub_cancel_right u (c • x)) ▸ D.sub_mem ((zero _).mp hit) (D.smul_mem c hx))
  change M *ᵥ x=0
  ext i
  change (M *ᵥ x) i=0
  simpa only [dot,dotProduct_single_one] using (show (M *ᵥ x) ⬝ᵥ Pi.single i 1=0 from ortho (Pi.single i 1))

theorem codimensionTwoSpan_markedFrame {k : Type} [Field k] {m n : ℕ}
    {V H : Submodule k (Vec k n)} (inside : V≤H) (width : finrank k V=m) (hd : finrank k H+1=n)
    (ambient : m+2=n) :
    ∃ (L : Vec k m →ₗ[k] Vec k n) (N : Vec k 2 →ₗ[k] Vec k n) (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n),
      Function.Injective L ∧ L.range=V ∧ (∀ x t,E (x,t)=L x+N t) ∧
      (∀ x t,E (x,t)∈H ↔ t 0=0) ∧ N ![0,1]∈H ∧ N ![0,1]∉V := by
  classical
  let b := (finBasisOfFinrankEq k V width).equivFun.symm
  let L := V.subtype.comp b.toLinearMap
  have range : L.range=V := by
    rw [show L=V.subtype.comp b.toLinearMap from rfl,LinearMap.range_comp_of_range_eq_top _ b.range,Submodule.range_subtype]
  have inj : Function.Injective L := V.subtype_injective.comp b.injective
  have small : ¬H≤V := fun h ↦ by have := Submodule.finrank_mono h;omega
  obtain ⟨p,ph,off⟩ := Set.not_subset.mp small
  have proper : H≠⊤ := by rintro rfl;rw [finrank_top,finrank_fin_fun] at hd;omega
  obtain ⟨q,nq⟩ := SetLike.exists_notMem_of_ne_top H proper
  let proj := fun i : Fin 2 ↦ LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) i
  let N := (proj 0).smulRight q+(proj 1).smulRight p
  have normal (t : Vec k 2) : N t=t 0 • q+t 1 • p := rfl
  let W := L.coprod N
  have value (x t) : W (x,t)=L x+N t := rfl
  have hspan : V ⊔ k ∙ p=H := Submodule.eq_of_le_of_finrank_eq
    (sup_le inside ((Submodule.span_singleton_le_iff_mem ..).mpr ph)) ((Submodule.finrank_sup_span_singleton off).trans (by omega))
  have all : H ⊔ k ∙ q=⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [Submodule.finrank_sup_span_singleton nq,hd,finrank_fin_fun])
  have sur : W.range=⊤ := by
    apply top_unique
    rw [←all,←hspan]
    have contains : V≤W.range := by
      rintro v hv
      obtain ⟨x,rfl⟩ : v∈L.range := range.symm ▸ hv
      exact ⟨(x,0),by rw [value,map_zero,add_zero]⟩
    refine sup_le (sup_le contains ((Submodule.span_singleton_le_iff_mem ..).mpr ?_))
      ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
    · exact ⟨(0,![0,1]),by simp [value,normal]⟩
    · exact ⟨(0,![1,0]),by simp [value,normal]⟩
  have dims : finrank k (Vec k m × Vec k 2)=finrank k (Vec k n) := by simpa using ambient
  have onto := LinearMap.range_eq_top.mp sur
  let E := LinearEquiv.ofBijective W ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  refine ⟨L,N,E,inj,range,value,?_,by simpa [normal] using ph,by simpa [normal] using off⟩
  intro x t
  change L x+N t∈H ↔ t 0=0
  have xh := inside (range ▸ L.mem_range_self x)
  have rh := H.add_mem xh (H.smul_mem (t 1) ph)
  rw [normal,show L x+(t 0 • q+t 1 • p)=t 0 • q+(L x+t 1 • p) by abel]
  constructor
  · intro h
    by_contra nz
    have m := H.smul_mem (t 0)⁻¹ (H.sub_mem h rh)
    rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ nz,one_smul] at m
    exact nq m
  · intro ht
    simpa [ht] using rh

theorem quadricSharedRoot_groundPencil_withFlagData {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] {n m r : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k n)} {A E S T : Submodule (Alg k) (Vec (Alg k) n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) r) (width : finrank (Alg k) S+3=n)
    (tensor : sharedRootTensorFlag (geometric F) E S T (baseSpace H)) (zero : ∀ x∈T,eval x (geometric F)=0)
    (nonsplit : ¬∃ U : Submodule k (Vec k n),baseSpace U=S) (ambient : m+2=n) :
    ∃ (D V : Submodule k (Vec k n)) (L : Vec k m →ₗ[k] Vec k n) (N : Vec k 2 →ₗ[k] Vec k n)
      (J : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n) (P : Pencil k m),
      baseSpace V=T ∧ L.range=V ∧ (∀ x t,J (x,t)=L x+N t) ∧ (∀ x t,J (x,t)∈H ↔ t 0=0) ∧
      (∀ x t,eval (J (x,t)) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
      (∀ x,quad P.M₁ x=0 ↔ L x∈D) ∧ P.M₁.mulVecLin.ker=D.comap L ∧ P.M₁.rank=2 ∧
      (D : Set (Vec k n))={x | x∈H ∧ ∀ d∈H,eval x (polar F d)=0} ∧
      (∀ t : Vec k 2,t 0≠0 → r≤(P.matrix t).rank ∧ (P.matrix t).rank≤r+2) ∧
      Function.Injective L ∧ (∀ t x,quad (P.matrix t) x=eval (L x) (polar F (N t))) ∧
      ∃ S' : Submodule (Alg k) (Vec (Alg k) n),baseSpace D=S⊓S' ∧ S⊔S'=T := by
  obtain ⟨S',V,D,_,desc,ds,total,vsize,dsize,van,_,sing⟩ := quadricSharedRoot_groundSectionPair
    hom flag width tensor zero nonsplit
  have inside : V≤H := by
    intro x hx
    have lift : extendVec (algebraMap k (Alg k)) x∈baseSpace V := Submodule.subset_span ⟨x,hx,rfl⟩
    have h : x∈planeFieldPoints k (baseSpace H) := tensor.2.2.1 (desc ▸ lift)
    exact (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) ▸ h
  have dv : D≤V := by
    intro x hx
    have lift : extendVec (algebraMap k (Alg k)) x∈baseSpace D := Submodule.subset_span ⟨x,hx,rfl⟩
    have mem : extendVec (algebraMap k (Alg k)) x∈S ⊓ S' := ds ▸ lift
    have h : x∈planeFieldPoints k (baseSpace V) := desc.symm ▸ (total ▸ ((le_sup_left : S≤S ⊔ S') mem.1))
    exact (show planeFieldPoints k (baseSpace V)=V from planeFieldPoints_extension V) ▸ h
  have hd : finrank k H+1=n := by simpa only [baseSpace_finrank] using flag.2.2.1
  obtain ⟨L,N,J,inj,ran,frame,mask,ph,off⟩ := codimensionTwoSpan_markedFrame inside (by omega : finrank k V=m) hd ambient
  obtain ⟨P,form,polar⟩ := codimensionTwoSpan_framedPencil hom L N J frame (fun x ↦ van _ (ran ▸ L.mem_range_self x))
  have spec (x : Vec k m) : quad P.M₁ x=0 ↔ L x∈D := by
    have id := polar ![0,1] x
    simp only [Pencil.matrix,Matrix.cons_val_zero,Matrix.cons_val_one,zero_smul,one_smul,zero_add] at id
    rw [id]
    exact cubicSection_polarTest_ground F inside (by omega) sing (fun x hx ↦ zero x (desc ▸ hx)) ph off _ (ran ▸ L.mem_range_self x)
  have ker := quadraticKernel_of_linearZeroSet P.M₁ P.sym₁ (D.comap L) spec
  have sk := (Submodule.equivMapOfInjective L inj (D.comap L)).finrank_eq
  rw [Submodule.map_comap_eq,ran,inf_eq_right.mpr dv] at sk
  have rk := P.M₁.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,ker,sk] at rk
  refine ⟨D,V,L,N,J,P,desc,ran,frame,mask,form,spec,ker,by omega,sing,?_,inj,polar,S',ds,total⟩
  intro t ht
  have sub : S≤baseSpace L.range := by rw [ran,desc];exact (sharedRootTensor_dimensions tensor).1
  have dim : finrank (Alg k) S+1=finrank (Alg k) (baseSpace L.range) := by
    rw [ran,desc];exact (sharedRootTensor_dimensions tensor).2.1
  have offH : N t∉H := fun h ↦ ht ((mask 0 t).mp (by rwa [frame,map_zero,zero_add]))
  exact quadricGroundPencil_offHyperplane_rank hom flag L inj sub dim (N t) offH (P.matrix t)
    ((P.sym₀.smul _).add (P.sym₁.smul _)) (polar t)

theorem quadricSharedRoot_groundPencil_withRanks {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] {n m r : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k n)} {A E S T : Submodule (Alg k) (Vec (Alg k) n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) r) (width : finrank (Alg k) S+3=n)
    (tensor : sharedRootTensorFlag (geometric F) E S T (baseSpace H)) (zero : ∀ x∈T,eval x (geometric F)=0)
    (nonsplit : ¬∃ U : Submodule k (Vec k n),baseSpace U=S) (ambient : m+2=n) :
    ∃ (D V : Submodule k (Vec k n)) (L : Vec k m →ₗ[k] Vec k n) (N : Vec k 2 →ₗ[k] Vec k n)
      (J : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n) (P : Pencil k m),
      baseSpace V=T ∧ L.range=V ∧ (∀ x t,J (x,t)=L x+N t) ∧ (∀ x t,J (x,t)∈H ↔ t 0=0) ∧
      (∀ x t,eval (J (x,t)) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
      (∀ x,quad P.M₁ x=0 ↔ L x∈D) ∧ P.M₁.mulVecLin.ker=D.comap L ∧ P.M₁.rank=2 ∧
      (D : Set (Vec k n))={x | x∈H ∧ ∀ d∈H,eval x (polar F d)=0} ∧
      ∀ t : Vec k 2,t 0≠0 → r≤(P.matrix t).rank ∧ (P.matrix t).rank≤r+2 := by
  obtain ⟨D,V,L,N,J,P,desc,ran,frame,mask,form,spec,ker,rk,sing,bounds,_⟩ :=
    quadricSharedRoot_groundPencil_withFlagData hom flag width tensor zero nonsplit ambient
  exact ⟨D,V,L,N,J,P,desc,ran,frame,mask,form,spec,ker,rk,sing,bounds⟩

theorem quadricSharedRoot_groundPencil {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] {n m r : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k n)} {A E S T : Submodule (Alg k) (Vec (Alg k) n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) r) (width : finrank (Alg k) S+3=n)
    (tensor : sharedRootTensorFlag (geometric F) E S T (baseSpace H)) (zero : ∀ x∈T,eval x (geometric F)=0)
    (nonsplit : ¬∃ U : Submodule k (Vec k n),baseSpace U=S) (ambient : m+2=n) :
    ∃ (D V : Submodule k (Vec k n)) (L : Vec k m →ₗ[k] Vec k n) (N : Vec k 2 →ₗ[k] Vec k n)
      (J : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n) (P : Pencil k m),
      baseSpace V=T ∧ L.range=V ∧ (∀ x t,J (x,t)=L x+N t) ∧ (∀ x t,J (x,t)∈H ↔ t 0=0) ∧
      (∀ x t,eval (J (x,t)) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
      (∀ x,quad P.M₁ x=0 ↔ L x∈D) ∧ P.M₁.mulVecLin.ker=D.comap L ∧ P.M₁.rank=2 ∧
      (D : Set (Vec k n))={x | x∈H ∧ ∀ d∈H,eval x (polar F d)=0} := by
  obtain ⟨D,V,L,N,J,P,desc,ran,frame,mask,form,spec,ker,rk,sing,_⟩ :=
    quadricSharedRoot_groundPencil_withRanks hom flag width tensor zero nonsplit ambient
  exact ⟨D,V,L,N,J,P,desc,ran,frame,mask,form,spec,ker,rk,sing⟩

end DimensionGrowth
