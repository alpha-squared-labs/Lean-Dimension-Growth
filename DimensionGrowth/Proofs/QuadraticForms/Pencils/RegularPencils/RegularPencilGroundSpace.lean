/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSixSpaceDescent
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! A regular pencil with at least five tangent variables has a unique maximal
contained tangent space over its geometric field. This space descends to the ground field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

namespace Pencil
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- The unique tangent subspace of a pencil regular modulo its radical,
lifted through an arbitrary original vertex. -/
theorem regularModRadical_space_original {m : ℕ} (hm : 5≤m) (P : Pencil k m) {F : Poly k n}
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (onto : Function.Surjective R)
    (values : ∀ x, eval x F=quad (P.matrix (R x).2) (R x).1 +
      dot (fun i ↦ eval (R x).2 (P.b i)) (R x).1 + eval (R x).2 P.C)
    (eff : effective F=m+2) (minimum : P.minRank 3) (regular : P.regularModRadical) :
    let S := ((LinearMap.snd k (Vec k m) (Vec k 2)).comp R).ker
    finrank k S+2=n ∧ (∀ x∈S, eval x F=0) ∧
      ∀ U : Submodule k (Vec k n), n≤finrank k U+2 → (∀ x∈U, eval x F=0) → U=S := by
  let T := (LinearMap.snd k (Vec k m) (Vec k 2)).comp R
  have sur : Function.Surjective T := Prod.snd_surjective.comp onto
  have ds := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at ds
  have dr := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at dr
  refine ⟨(Nat.add_comm (finrank k T.ker) 2).trans ds,?_,?_⟩
  · intro x hx
    have vanish {g : Poly k 2} {a : ℕ} (hom : g.IsHomogeneous (a+1)) : eval (0 : Vec k 2) g=0 := by
      simpa using hom.eval_smul (0:k) (0 : Vec k 2)
    rw [values,show (R x).2=0 from hx]
    simp only [vanish P.cubic,fun i ↦ vanish (P.bquad i)]
    simp [Pencil.matrix,quad,dot]
  intro U large contained
  let L := R.comp U.subtype
  have dims := L.finrank_range_add_finrank_ker
  have ker : finrank k L.ker≤finrank k R.ker := by
    rw [←Submodule.finrank_map_subtype_eq U L.ker,show L=R.comp U.subtype from rfl,
      LinearMap.ker_comp,Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have image := P.regularModRadical_space_unique hm minimum regular (P.commonRadical_output_ne_zero eff ⟨R,onto,values⟩) L.range (by omega) (by
    rintro z ⟨u,rfl⟩
    exact (values u.val).symm.trans (contained u.val u.property))
  have inc : U≤T.ker := by
    intro x hx
    change R x∈(LinearMap.snd k (Vec k m) (Vec k 2)).ker
    rw [←image]
    exact L.mem_range_self ⟨x,hx⟩
  exact Submodule.eq_of_le_of_finrank_le (S₁:=U) (S₂:=T.ker) inc (by omega)

/-- The six-variable active radical gives a unique tangent subspace in the original coordinates. -/
theorem six_activeSpace_original (P : Pencil k 6) {F : Poly k n}
    (R : Vec k n →ₗ[k] (Vec k 6 × Vec k 2)) (onto : Function.Surjective R)
    (values : ∀ x, eval x F=quad (P.matrix (R x).2) (R x).1 +
      dot (fun i ↦ eval (R x).2 (P.b i)) (R x).1 + eval (R x).2 P.C)
    (eff : effective F=8) (minimum : P.minRank 3) (active : sixActiveRadical P) :
    let S := ((LinearMap.snd k (Vec k 6) (Vec k 2)).comp R).ker
    finrank k S+2=n ∧ (∀ x∈S, eval x F=0) ∧
      ∀ U : Submodule k (Vec k n), n≤finrank k U+2 → (∀ x∈U, eval x F=0) → U=S :=
  P.regularModRadical_space_original (by decide) R onto values eff minimum (P.sixActive_regularModRadical active)

end Pencil

/-- The preimage of the unique tangent space of a pencil regular modulo
its common radical descends in the original coordinates. -/
theorem regularModRadical_groundSpace {K : Type} [Field K] [CharZero K] {n m : ℕ} (hm : 5≤m)
    (F : Poly K n) (present : pencilCase F m Pencil.regularModRadical) :
    ∃ S : Submodule K (Vec K n), finrank K S+2=n ∧ (∀ x∈baseSpace S, eval x (geometric F)=0) ∧
      ∀ U : Submodule (Alg K) (Vec (Alg K) n), n≤finrank (Alg K) U+2 →
        (∀ x∈U, eval x (geometric F)=0) → U=baseSpace S := by
  obtain ⟨P,eff,⟨R,onto,values⟩,minimum,regular⟩ := present
  let S := ((LinearMap.snd (Alg K) (Vec (Alg K) m) (Vec (Alg K) 2)).comp R).ker
  obtain ⟨rank,van,unique⟩ := P.regularModRadical_space_original hm R onto values ((effective_baseChange F).trans eff) minimum regular
  change finrank (Alg K) S+2=n at rank
  have desc : baseSpace (planeFieldPoints K S)=S := by
    apply baseSpace_of_galoisStable
    intro σ
    apply congrArg SetLike.coe (unique (geometricPlaneAction n σ S)
      (by rw [geometricPlaneAction_finrank,rank]) ?_)
    rintro _ ⟨u,hu,rfl⟩
    have fixed : map σ.toRingHom (geometric F)=geometric F := by
      rw [geometric,MvPolynomial.map_map]
      exact congrArg (fun h : K →+* Alg K ↦ map h F) (RingHom.ext σ.commutes)
    have eq := MvPolynomial.map_eval σ.toRingHom u (geometric F)
    rw [fixed,van u hu,map_zero] at eq
    exact eq.symm
  refine ⟨planeFieldPoints K S,?_,?_⟩
  · rwa [←baseSpace_finrank,desc]
  · rw [desc]
    exact ⟨van,unique⟩

/-- In every original coordinate system, the preimage of the
tangential six-space is defined over the field of the cubic. -/
theorem sixActive_groundSpace {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (present : pencilCase F 6 sixActiveRadical) :
    ∃ S : Submodule K (Vec K n), finrank K S+2=n ∧ (∀ x∈baseSpace S, eval x (geometric F)=0) ∧
      ∀ U : Submodule (Alg K) (Vec (Alg K) n), n≤finrank (Alg K) U+2 →
        (∀ x∈U, eval x (geometric F)=0) → U=baseSpace S := by
  obtain ⟨P,eff,model,minimum,active⟩ := present
  exact regularModRadical_groundSpace (by decide) F ⟨P,eff,model,minimum,P.sixActive_regularModRadical active⟩

end DimensionGrowth

open scoped Classical
namespace DimensionGrowth.RegularPencil
variable {k : Type} [Field k] {m : ℕ}

/-- The two positive normal projection dimensions are excluded respectively
by a member of rank at least three and an invertible member of rank m. -/
theorem model_unique [NeZero (2:k)] (hm : 5≤m) (P : Pencil k m) (reg : P.regular) (minimum : P.minRank 3)
    (U : Submodule k (Vec k m × Vec k 2)) (large : m≤finrank k U)
    (van : ∀ z∈U,quad (P.matrix z.2) z.1+dot (fun i ↦ eval z.2 (P.b i)) z.1+eval z.2 P.C=0) :
    U=(LinearMap.snd k (Vec k m) (Vec k 2)).ker := by
  let N := (LinearMap.snd k (Vec k m) (Vec k 2)).comp U.subtype
  let A := (LinearMap.fst k (Vec k m) (Vec k 2)).comp (U.subtype.comp N.ker.subtype)
  let W := A.range
  have inj : Function.Injective A := by
    intro x y eq
    exact Subtype.ext (Subtype.ext (Prod.ext eq (x.property.trans y.property.symm)))
  have wd : finrank k W=finrank k N.ker := LinearMap.finrank_range_of_inj inj
  have bound (t : Vec k 2) (ht : t∈N.range) : 2*finrank k W≤m+finrank k (P.matrix t).mulVecLin.ker := by
    refine (isotropicSpace_radical_dimension (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)) W ?_).trans
      (Nat.add_le_add_left (Submodule.finrank_mono inf_le_right) m)
    rintro _ ⟨z,rfl⟩
    obtain ⟨v,rfl⟩ := ht
    have dir : (A z,(0:Vec k 2))∈U := (show (A z,(0:Vec k 2))=z.val.val from Prod.ext rfl z.property.symm) ▸ z.val.property
    exact P.tangent_isotropic van (x:=v.val.1) (t:=v.val.2) v.property dir
  have dims := N.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le N.range
  rw [finrank_fin_fun] at cap
  have both (t : Vec k 2) : (P.matrix t).rank+finrank k (P.matrix t).mulVecLin.ker=m := by
    simpa only [finrank_range_mulVecLin,finrank_fin_fun] using (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
  have nr : N.range=⊥ := by
    by_contra nz
    obtain ⟨t,ht,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    have lo := minimum t nt
    have pair := both t
    have sz := bound t ht
    have dimN : finrank k N.range=2 := by omega
    have full := Submodule.eq_top_of_finrank_eq (by rw [dimN,finrank_fin_fun])
    obtain ⟨p,unit⟩ := reg
    have peak := both p
    rw [rank_of_det_ne_zero unit,Fintype.card_fin] at peak
    have impossible := bound p (full ▸ Submodule.mem_top)
    omega
  have sub : U≤(LinearMap.snd k (Vec k m) (Vec k 2)).ker := fun z hz ↦
    (Submodule.mem_bot k).mp (nr ▸ N.mem_range_self ⟨z,hz⟩)
  apply Submodule.eq_of_le_of_finrank_le sub
  have z := (LinearMap.snd k (Vec k m) (Vec k 2)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr Prod.snd_surjective,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun] at z
  omega

/-- The tangent subspace in the given coordinates of the essential quotient. -/
theorem containedSpace [NeZero (2:k)] (hm : 5≤m) (F : Poly k (m+2)) (P : Pencil k m)
    (model : P.hasModel F) (minimum : P.minRank 3) (reg : P.regular) :
    ∃ S : Submodule k (Vec k (m+2)),finrank k S=m ∧ (∀ x∈S,eval x F=0) ∧
      ∀ U : Submodule k (Vec k (m+2)),m≤finrank k U → (∀ x∈U,eval x F=0) → U=S := by
  obtain ⟨R,sur,value⟩ := model
  have dims : finrank k (Vec k (m+2))=finrank k (Vec k m × Vec k 2) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective R ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  let N := (LinearMap.snd k (Vec k m) (Vec k 2)).comp R
  have rank := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Prod.snd_surjective.comp sur),finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  refine ⟨N.ker,by omega,?_,?_⟩
  · intro x hx
    have zero {g : Poly k 2} {a : ℕ} (hom : g.IsHomogeneous (a+1)) : eval (0 : Vec k 2) g=0 := by
      simpa using hom.eval_smul (0:k) (0:Vec k 2)
    rw [value]
    dsimp only
    rw [show (R x).2=0 from hx]
    simp only [zero P.cubic,fun i ↦ zero (P.bquad i)]
    simp [Pencil.matrix,quad,dot]
  intro U large van
  have eq := model_unique hm P reg minimum (U.map e.toLinearMap) (large.trans_eq (e.finrank_map_eq U).symm)
    (by rintro _ ⟨x,hx,rfl⟩; exact (value x).symm.trans (van x hx))
  have sub : U≤N.ker := fun x hx ↦ show e x∈(LinearMap.snd k (Vec k m) (Vec k 2)).ker from eq ▸ ⟨x,hx,rfl⟩
  exact Submodule.eq_of_le_of_finrank_le sub (by omega)

theorem groundSpace [IsGalois k (Alg k)] [NeZero (2:k)] (hm : 5≤m) (F : Poly k (m+2)) (P : Pencil (Alg k) m)
    (model : P.hasModel (geometric F)) (minimum : P.minRank 3) (reg : P.regular) :
    ∃ S : Submodule k (Vec k (m+2)),finrank k S=m ∧ (∀ x∈baseSpace S,eval x (geometric F)=0) ∧
      ∀ U : Submodule (Alg k) (Vec (Alg k) (m+2)),m≤finrank (Alg k) U → (∀ x∈U,eval x (geometric F)=0) → U=baseSpace S := by
  let ι := algebraMap k (Alg k)
  have : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  obtain ⟨T,dim,van,unique⟩ := containedSpace hm (geometric F) P model minimum reg
  have desc : baseSpace (planeFieldPoints k T)=T := by
    apply baseSpace_of_galoisStable; intro σ
    apply congrArg SetLike.coe (unique (geometricPlaneAction (m+2) σ T) (by rw [geometricPlaneAction_finrank,dim]) ?_)
    rintro _ ⟨x,hx,rfl⟩
    change eval (extendVec σ.toRingHom x) (geometric F)=0
    rw [geometricAut_eval,van x hx,map_zero]
  exact ⟨_,by rw [←baseSpace_finrank,desc,dim],by simpa only [desc] using van,fun U hi on ↦ (unique U hi on).trans desc.symm⟩

end DimensionGrowth.RegularPencil
