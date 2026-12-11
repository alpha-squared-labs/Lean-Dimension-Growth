/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateExtensionRows
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericJumpHypersurface

/-! The unnormalized fixed-scalar phase on the three original hyperplane
complements, with a marking coordinate and the nine original covectors. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

def nineMarkedRegularTwists (F : Poly k 9) (H : Submodule k (Vec k 9)) (h : Vec k 9)
    (σ ρ : k) : Twists k 1 9 9 where
  domain _ := let η := algebraMap k (Alg k)
    {x | x∉baseSpace H ∧ x+extendVec η h∉baseSpace H ∧ x+extendVec η (ρ • h)∉baseSpace H}
  phase := rename (Fin.natAdd 1) (C ((1-ρ)*σ)*F+C (ρ*σ)*affineTranslate h F)
  outputs i := X (i.natAdd 1)

theorem nineMarkedRegularTwists_size : ∃ b,∀ (k : Type) [Field k] (F : Poly k 9) (H : Submodule k (Vec k 9)),
    F.IsHomogeneous 3 → finrank k H=8 → ∀ (h : Vec k 9) (σ ρ : k), (nineMarkedRegularTwists F H h σ ρ).size b := by
  obtain ⟨b,size⟩ := polynomialTwists_size 1 9 9 15 3
  refine ⟨b,?_⟩
  intro k _ F H hom dim h σ ρ
  let T := nineMarkedRegularTwists F H h σ ρ
  let K := Alg k
  let η := algebraMap k K
  obtain ⟨L,one,_,_,hyper⟩ := hyperplaneFactor (baseSpace H) ((baseSpace_finrank H).trans dim) 0 (by simp)
  let Q := L * affineTranslate (extendVec η h) L * affineTranslate (extendVec η (ρ • h)) L
  have degree : Q.totalDegree≤3 := by
    apply (totalDegree_mul ..).trans
    have total := totalDegree_mul L (affineTranslate (extendVec η h) L)
    rw [affineTranslate_degree,one] at total
    rw [affineTranslate_degree,one]
    omega
  let D := rename (Fin.natAdd 1) Q
  have mask : joint T.domain={x | eval x D≠0} := by
    ext z
    have mem (x : Vec K 9) : x∈baseSpace H ↔ eval x L=0 := Set.ext_iff.mp hyper x
    change (back z∉baseSpace H ∧ back z+extendVec η h∉baseSpace H ∧
      back z+extendVec η (ρ • h)∉baseSpace H) ↔ eval z D≠0
    simp only [D,eval_rename,Q,map_mul,affineTranslate_eval,mem,mul_ne_zero_iff,Function.comp_def]
    tauto
  apply size k T rfl
  · rw [mask]
    exact Fourier.principalCut_complexity D ((totalDegree_rename_le ..).trans degree)
  · apply (totalDegree_rename_le ..).trans
    have multiply (a : k) (P : Poly k 9) : (C a*P).totalDegree≤P.totalDegree := by
      simpa only [totalDegree_C,zero_add] using totalDegree_mul (C a) P
    exact (totalDegree_add ..).trans (max_le ((multiply ..).trans hom.totalDegree_le)
      ((multiply ..).trans ((affineTranslate_degree ..).le.trans hom.totalDegree_le)))
  · intro i
    exact (totalDegree_X _).le.trans (by decide)
  · intro τ z x
    let f := extendVec (n:=9) τ.toRingHom
    have inj : Function.Injective f := fun _ _ e ↦ funext fun i ↦ τ.injective (congrFun e i)
    have image : f '' (baseSpace H : Set (Vec K 9))=baseSpace H := congrArg SetLike.coe (geometricPlaneAction_baseSpace τ H)
    have mem (y : Vec K 9) : f y∈baseSpace H ↔ y∈baseSpace H := by
      exact (Set.ext_iff.mp image (f y)).symm.trans inj.mem_set_image
    have plus (u : Vec k 9) : f x+extendVec η u=f (x+extendVec η u) := by
      funext i
      exact (congrArg (τ (x i)+·) (τ.commutes (u i)).symm).trans (τ.map_add ..).symm
    change (f x∉baseSpace H ∧ f x+extendVec η h∉baseSpace H ∧ f x+extendVec η (ρ • h)∉baseSpace H) ↔ _
    simp only [plus,mem]
    rfl

theorem nineMarkedRegularTwists_extensionTrace [Fintype k] {E : Type} [Field E] [Fintype E]
    [Algebra k E] [FiniteDimensional k E] (ι : E →ₐ[k] Alg k) (ψ : AddChar k ℂ) (F : Poly k 9)
    (H : Submodule k (Vec k 9)) (h : Vec k 9) (σ ρ : k) (z : Vec E (1+9)) :
    let T := nineMarkedRegularTwists F H h σ ρ
    let j := algebraMap k E
    let h' := extendVec j h
    let P := map j F
    let J := planeFieldExtension E H
    extensionSum T.family ι ψ z=phaseSum (extendChar ψ) {x | x∉J ∧ x+h'∉J ∧ x+j ρ • h'∉J}
      (fun x ↦ ((1-j ρ)*j σ)*eval x P+(j ρ*j σ)*eval (x+h') P+dot (back z) x) := by
  intro T j h' P J
  let _ : Algebra E (Alg k) := ι.toRingHom.toAlgebra
  let _ : IsScalarTower k E (Alg k) := IsScalarTower.of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=9) ι.toRingHom
  have pulled : planeFieldPoints E (baseSpace H)=J := by
    rw [←show planeFieldExtension (Alg k) J=baseSpace H from planeFieldExtension_tower H,planeFieldPoints_extension]
  have mem (x : Vec E 9) : lift x∈baseSpace H ↔ x∈J := SetLike.ext_iff.mp pulled x
  have plus (x : Vec E 9) (u : Vec k 9) : lift x+extendVec η u=lift (x+extendVec j u) := by
    funext i
    exact (congrArg (ι (x i)+·) (ι.commutes (u i)).symm).trans (ι.map_add ..).symm
  have times : extendVec j (ρ • h)=j ρ • h' := funext fun i ↦ j.map_mul ρ (h i)
  have eq (x : Vec E 9) : eval (lift x) (geometric F)=ι (eval x P) := by
    have e := MvPolynomial.map_eval ι.toRingHom x P
    rw [show P=map j F from rfl,map_map,show ι.toRingHom.comp j=η from RingHom.ext ι.commutes] at e
    exact e.symm
  have value (x : Vec E 9) : T.family.value (extendVec ι.toRingHom z) (lift x)=
      ι (((1-j ρ)*j σ)*eval x P+(j ρ*j σ)*eval (x+h') P+dot (back z) x) := by
    let u := front (n:=9) (extendVec ι.toRingHom z)
    have coords : Fin.append u (lift x) ∘ Fin.natAdd 1=lift x := funext (Fin.append_right _ _)
    change eval (Fin.append u (lift x)) (geometric T.phase)+dot (back (extendVec ι.toRingHom z))
      (fun i ↦ eval (Fin.append u (lift x)) (geometric (T.outputs i)))=_
    simp only [T,nineMarkedRegularTwists,geometric,map_rename,map_add,map_mul,map_C,map_X,eval_rename,
      coords,eval_C,eval_X,Fin.append_right,affineTranslate_map,affineTranslate_eval]
    change (_*eval (lift x) (geometric F)+_*eval (lift x+extendVec η h) (geometric F))+_=_
    rw [plus,eq,eq]
    simp only [dot,back,extendVec,map_mul,map_sub,map_one,map_sum,show ∀ a,ι (j a)=η a from ι.commutes]
    rfl
  have inv (a : E) : geometricValue ι (ι a)=a := Function.leftInverse_invFun ι.injective a
  have one : geometricValue ι 1=1 := (congrArg (geometricValue ι) ι.map_one.symm).trans (inv 1)
  unfold extensionSum phaseSum
  apply Finset.sum_congr rfl
  intro x _
  have mask : lift x∈T.family.domain (extendVec ι.toRingHom z) ↔ x∉J ∧ x+h'∉J ∧ x+j ρ • h'∉J := by
    change (lift x∉baseSpace H ∧ lift x+extendVec η h∉baseSpace H ∧ lift x+extendVec η (ρ • h)∉baseSpace H) ↔ _
    rw [plus,plus,times,mem,mem,mem]
  have unit : T.family.unit (extendVec ι.toRingHom z) (lift x)=1 := by simp [Twists.family,T,nineMarkedRegularTwists,geometric]
  change (if lift x∈T.family.domain _ then ((quadraticChar E (geometricValue ι (T.family.unit _ (lift x)))):ℂ)*
    extendChar ψ (geometricValue ι (T.family.value _ (lift x))) else 0)=_
  simp only [mask,unit,one,map_one,Int.cast_one,one_mul,value,inv,Set.mem_ofPred_eq]

end DimensionGrowth
