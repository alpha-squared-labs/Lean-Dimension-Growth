/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianEndpoints
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianEndpoints
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitTransverseChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters

/-! On an invertible Hermitian matrix frequency the rational
transverse chart is a binary norm quadric over the residue field.
Both endpoint scalars, as well as their ratio, stay in that field. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

private def conjugateBlock (k : Type) [Field k] [Fintype k] {E : Type} [Field E] [Algebra k E]
    (x : Vec E 2) : Vec E 2 := hermitianConj k E ∘ x

private def hermitianEmbed (z : k × k × Vec E 2) : E × E × Vec E 4 :=
  (algebraMap k E z.1,algebraMap k E z.2.1,segreAxisBlocks false z.2.2 (conjugateBlock k z.2.2))

omit [Fintype E] in
private theorem conjugate_add (x p : Vec E 2) :
    conjugateBlock k (x+p)=conjugateBlock k x+conjugateBlock k p := by funext i;exact map_add _ _ _

omit [Fintype E] in
private theorem conjugate_sub (x p : Vec E 2) (u : E) (t : k) :
    conjugateBlock k (u • x-(algebraMap k E t) • p)=hermitianConj k E u • conjugateBlock k x-
      (algebraMap k E t) • conjugateBlock k p := by
  funext i
  change hermitianConj k E (u*x i-algebraMap k E t*p i)=_
  rw [map_sub,map_mul,map_mul,show hermitianConj k E (algebraMap k E t)=_ from (FiniteField.frobeniusAlgHom k E).commutes t];rfl

private theorem hermitianEmbed_open (p : Vec E 2) (W : Vec E 4) (z : k × k × Vec E 2) :
    segrePairOpen (segreAxisBlocks false p (conjugateBlock k p)) W (hermitianEmbed z) ↔ segreHermitianPairOpen p W z := by
  obtain ⟨b,r,x⟩ := z
  have sh : segreAxisBlocks false x (conjugateBlock k x)+segreAxisBlocks false p (conjugateBlock k p)=
      segreAxisBlocks false (x+p) (conjugateBlock k (x+p)) := (rulingBlocks_add ..).trans (congrArg _ (conjugate_add x p).symm)
  dsimp only [segrePairOpen,hermitianEmbed,segreHermitianPairOpen]
  rw [sh,show ∀ u : Vec E 2,segreFourValues (segreAxisBlocks false u (conjugateBlock k u))=segreHermitianValue k u from fun _ ↦ rfl]
  simp only [show ∀ u : Vec E 2,segreFourValues (segreAxisBlocks false u (conjugateBlock k u))=segreHermitianValue k u from fun _ ↦ rfl,
    ne_eq,hermitianValue_zero,←map_add,←map_mul,map_eq_zero]
  tauto

omit [Fintype E] in
private theorem conjugateDet (x p : Vec E 2) : segreRulingDet (conjugateBlock k x) (conjugateBlock k p)=
    hermitianConj k E (segreRulingDet x p) := by simp only [segreRulingDet,conjugateBlock,Function.comp_apply,map_sub,map_mul]

def segreHermitianNormOpen (a : k) (z : E × k) : Prop :=
  a*Algebra.norm k z.1=z.2*(1-z.2) ∧ z.2≠0 ∧ z.2≠1

def segreHermitianTransversePoint (p X : Vec E 2) (a : k) (z : E × k) : k × k × Vec E 2 :=
  (a/z.2,a/(1-z.2),z.1 • X-(algebraMap k E z.2) • p)

private theorem normRatio (deg : finrank k E=2) (a : k) (na : a≠0) (u : E) (t : k)
    (nt : t≠0) (one : t≠1) (shell : a*Algebra.norm k u=t*(1-t)) :
    u≠0 ∧ algebraMap k E t*(1-algebraMap k E t)/(algebraMap k E a*u)=hermitianConj k E u := by
  let ι := algebraMap k E
  have nu : u≠0 := fun zero ↦ mul_ne_zero nt (sub_ne_zero.mpr one.symm) (by simpa [zero] using shell.symm)
  have eq := congrArg ι shell
  simp only [ι,map_mul,map_sub,map_one,hermitianConj_norm deg] at eq
  exact ⟨nu,(div_eq_iff (mul_ne_zero ((map_ne_zero_iff _ ι.injective).mpr na) nu)).mpr (by linear_combination -eq)⟩

private theorem transverseEmbed {p X : Vec E 2} (a : k) (u : E) (t : k)
    (ratio : algebraMap k E t*(1-algebraMap k E t)/(algebraMap k E a*u)=hermitianConj k E u) :
    hermitianEmbed (segreHermitianTransversePoint p X a (u,t))=
      transverseData p (conjugateBlock k p) X (conjugateBlock k X) (algebraMap k E a) u (algebraMap k E t) := by
  simp only [hermitianEmbed,segreHermitianTransversePoint,transverseData,map_div₀,map_sub,map_one,ratio,conjugate_sub]

private theorem inverseShell (deg : finrank k E=2) (a : k) (p X : Vec E 2) (ind : segreRulingDet X p≠0)
    (b r : k) (x : Vec E 2) (u : E) (t : k) (nt : t≠0) (one : t≠1) (na : a≠0) (nu : u≠0)
    (eq : transverseData p (conjugateBlock k p) X (conjugateBlock k X) (algebraMap k E a) u (algebraMap k E t)=hermitianEmbed (b,r,x)) :
    segreHermitianNormOpen a (u,t) ∧ segreHermitianTransversePoint p X a (u,t)=(b,r,x) := by
  let ι := algebraMap k E
  let m := ι t*(1-ι t)/(ι a*u)
  have points := axis_blocks_injective false (show segreAxisBlocks false (u • X-ι t • p) (m • conjugateBlock k X-ι t • conjugateBlock k p)=
    segreAxisBlocks false x (conjugateBlock k x) from congrArg (fun z : E × E × Vec E 4 ↦ z.2.2) eq)
  have same := congrArg (conjugateBlock k) points.1
  rw [conjugate_sub] at same
  have independent : conjugateBlock k X≠0 := by
    intro zero
    have nx : X=0 := funext fun i ↦ (map_eq_zero _).mp (congrFun zero i)
    exact ind (by simp [nx,segreRulingDet])
  have matchM : m=hermitianConj k E u := smul_left_injective E independent (sub_left_injective (points.2.trans same.symm))
  have norm : a*Algebra.norm k u=t*(1-t) := by
    apply ι.injective
    rw [map_mul,map_mul,map_sub,map_one,hermitianConj_norm deg]
    have equal := (div_eq_iff (mul_ne_zero ((map_ne_zero_iff _ ι.injective).mpr na) nu)).mp matchM
    linear_combination -equal
  refine ⟨⟨norm,nt,one⟩,Prod.ext (ι.injective ?_) (Prod.ext (ι.injective ?_) points.1)⟩
  · change ι (a/t)=ι b
    rw [map_div₀];exact congrArg Prod.fst eq
  · change ι (a/(1-t))=ι r
    rw [map_div₀,map_sub,map_one];exact congrArg (fun z : E × E × Vec E 4 ↦ z.2.1) eq

/-- The original Hermitian double-endpoint fibre is in bijection
with all ground-field norm-quadric points of nonzero ratio distinct
from one, for every transverse Hermitian presentation of the output. -/
theorem segreHermitian_transverseFibre (deg : finrank k E=2) (p X : Vec E 2) (a : k) (na : a≠0)
    (ind : segreRulingDet X p≠0) :
    Set.BijOn (segreHermitianTransversePoint p X a) {z | segreHermitianNormOpen a z}
      {z | segreHermitianPairOpen p (algebraMap k E a • segreHermitianValue k p+segreHermitianValue k X) z} := by
  let ι := algebraMap k E
  let σ := hermitianConj k E
  have iv : segreRulingDet (conjugateBlock k X) (conjugateBlock k p)≠0 := (conjugateDet X p).trans_ne ((map_ne_zero_iff _ σ.injective).mpr ind)
  have ae := (map_ne_zero_iff _ ι.injective).mpr na
  refine ⟨?_,?_,?_⟩
  · rintro ⟨u,t⟩ ⟨shell,nt,one⟩
    obtain ⟨nu,m⟩ := normRatio deg a na u t nt one shell
    apply (hermitianEmbed_open ..).mp
    rw [transverseEmbed a u t m]
    apply transverseData_valid _ _ _ _ ind iv _ _ _ ae nu ((map_ne_zero_iff _ ι.injective).mpr nt)
    exact fun h ↦ one (ι.injective (h.trans ι.map_one.symm))
  · rintro ⟨u,t⟩ _ ⟨v,s⟩ _ eq
    have sc : a/t=a/s := congrArg Prod.fst eq
    have ts : t=s := inv_injective (mul_left_cancel₀ na (by simpa only [div_eq_mul_inv] using sc : a*t⁻¹=a*s⁻¹))
    subst s
    have pts : u • X-ι t • p=v • X-ι t • p := congrArg (fun z : k × k × Vec E 2 ↦ z.2.2) eq
    have nx : X≠0 := fun zero ↦ ind (by simp [zero,segreRulingDet])
    exact Prod.ext (smul_left_injective E nx (sub_left_injective pts)) rfl
  · rintro ⟨b,r,x⟩ hit
    have nb := left_ne_zero_of_mul (left_ne_zero_of_mul hit.1)
    have be := (map_ne_zero_iff _ ι.injective).mpr nb
    have original := (hermitianEmbed_open ..).mpr hit
    obtain ⟨u,v,nu,nv,one,eq⟩ := transverseData_surj p (conjugateBlock k p) X (conjugateBlock k X) ind iv
      (ι a) (ι b) (ι r) ae (segreAxisBlocks false x (conjugateBlock k x)) original
    have coeff : ι a/v=ι b := congrArg Prod.fst eq
    have ground : v=ι (a/b) := by
      rw [map_div₀];apply (eq_div_iff be).mpr
      calc v*ι b=ι b*v := mul_comm ..
           _=ι a := ((div_eq_iff nv).mp coeff).symm
    rw [ground] at eq nv one
    exact ⟨(u,a/b),inverseShell deg a p X ind b r x u _ (fun z ↦ nv (z ▸ ι.map_zero))
      (fun z ↦ one (z ▸ ι.map_one)) na nu eq⟩

/-- A single rational endpoint with invertible frequency provides the
transverse Hermitian presentation over the given quadratic extension. -/
theorem segreHermitian_invertiblePresentation (deg : finrank k E=2) (p : Vec E 2) (W : Vec E 4)
    (det : segreOutputDet W≠0) (z : k × k × Vec E 2) (hit : segreHermitianPairOpen p W z) :
    ∃ (a : k) (X : Vec E 2), a≠0 ∧ segreRulingDet X p≠0 ∧ W=algebraMap k E a • segreHermitianValue k p+segreHermitianValue k X := by
  obtain ⟨b,r,x⟩ := z
  obtain ⟨unit,_,_,eq⟩ := hit
  let ι := algebraMap k E
  let t := r/(b+r)
  let a := b*r/(b+r)
  have nm := right_ne_zero_of_mul unit
  have na : a≠0 := div_ne_zero (left_ne_zero_of_mul unit) nm
  obtain ⟨g,ng⟩ := FiniteField.norm_surjective k E (b+r)
  let X := g • (x+ι t • p)
  have comp := centre_complete (ι b) (ι r) (by rw [←map_add];exact (map_ne_zero_iff _ ι.injective).mpr nm)
    x (conjugateBlock k x) p (conjugateBlock k p)
  have con : conjugateBlock k (x+ι t • p)=conjugateBlock k x+ι t • conjugateBlock k p := by
    funext i
    change hermitianConj k E (x i+ι t*p i)=_
    rw [map_add,map_mul,show hermitianConj k E (ι t)=_ from (FiniteField.frobeniusAlgHom k E).commutes t];rfl
  have out : W=ι a • segreHermitianValue k p+segreHermitianValue k X := by
    rw [show segreHermitianValue k X=_ from segreHermitianValue_scale deg g _,ng,add_comm]
    change W=ι (b+r) • binarySegre (x+ι t • p) (conjugateBlock k (x+ι t • p))+ι a • binarySegre p (conjugateBlock k p)
    rw [con];simp only [a,t,map_div₀,map_mul,map_add];rw [comp]
    change W=ι b • segreHermitianValue k x+ι r • binarySegre (x+p) (conjugateBlock k x+conjugateBlock k p)
    rw [←conjugate_add];exact eq.symm
  have value := det_transverse (ι a) p (conjugateBlock k p) X (conjugateBlock k X)
  change segreOutputDet (ι a • segreHermitianValue k p+segreHermitianValue k X)=_ at value
  rw [←out] at value
  exact ⟨a,X,na,right_ne_zero_of_mul (left_ne_zero_of_mul (value.symm.trans_ne det)),out⟩

end DimensionGrowth
