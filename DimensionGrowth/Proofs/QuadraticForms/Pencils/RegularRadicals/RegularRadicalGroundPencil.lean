/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundSpace
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGeometricCertificate
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentBaseChange
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentComparison
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankWitnessDescent
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import Mathlib.Algebra.MvPolynomial.Funext

/-! Descend the regular-modulo-radical pencil over the actual field
of a finite residue cubic. An invertible binary change identifies all
geometric member ranks and a tangent change identifies the common kernels. -/

public noncomputable section
open Matrix Module MvPolynomial
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {m : ℕ}

private theorem ground_tangent_pencil (hm : 5≤m) [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (A : Pencil (Alg k) m) (model : A.hasModel (geometric F)) (minimum : A.minRank 3) (reg : A.regularModRadical) (eff : effective F=m+2) :
    ∃ (L : Vec k m →ₗ[k] Vec k (m+2)) (N : Vec k 2 →ₗ[k] Vec k (m+2))
      (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k (m+2)) (P : Pencil k m),
      (∀ x t, E (x,t)=L x+N t) ∧
      (∀ x t,eval (E (x,t)) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
      (∀ t x,quad (P.matrix t) x=eval (L x) (polar F (N t))) ∧
      (∀ x∈baseSpace L.range,eval x (geometric F)=0) ∧
      ∀ S : Submodule (Alg k) (Vec (Alg k) (m+2)), m≤finrank (Alg k) S →
        (∀ x∈S,eval x (geometric F)=0) → S=baseSpace L.range := by
  obtain ⟨S,dim,van,unique⟩ := groundSpace hm F A model minimum reg eff
  let b := (finBasisOfFinrankEq k S (by omega : finrank k S=m)).equivFun.symm
  let L := S.subtype.comp b.toLinearMap
  have range : L.range=S := by
    rw [show L=S.subtype.comp b.toLinearMap from rfl,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr b.surjective),Submodule.range_subtype]
  obtain ⟨N,E,split⟩ := codimensionTwoSpan_frame L (S.subtype_injective.comp b.injective) (rfl : m+2=(m+2))
  let ι := algebraMap k (Alg k)
  have ground (x) : eval (L x) F=0 := by
    apply ι.injective
    rw [map_zero,MvPolynomial.map_eval]
    exact van _ (Submodule.subset_span ⟨L x,(b x).property,rfl⟩)
  obtain ⟨P,form,tangent⟩ := codimensionTwoSpan_framedPencil hom L N E split ground
  refine ⟨L,N,E,P,split,form,tangent,range ▸ van,fun T high on ↦ ?_⟩
  exact range ▸ unique T (by omega) on


private theorem compare (hm : 5≤m) [Infinite k] [NeZero (2:k)] [NeZero (3:k)] {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (model : P.hasModel F) (minimum : P.minRank 3) (reg : P.regularModRadical)
    (output : ∀ w∈P.commonRadical,w≠0 → (∑ i,w i • P.b i)≠0)
    (L : Vec k m →ₗ[k] Vec k (m+2)) (N : Vec k 2 →ₗ[k] Vec k (m+2))
    (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k (m+2)) (split : ∀ x t,E (x,t)=L x+N t)
    (van : ∀ x,eval (L x) F=0) (M : Vec k 2 → Mat k m) (sym : ∀ t,(M t).IsSymm)
    (tangent : ∀ t x,quad (M t) x=eval (L x) (polar F (N t))) :
    ∃ (r : Vec k 2 ≃ₗ[k] Vec k 2) (e d : Vec k m ≃ₗ[k] Vec k m),
      (∀ t x,d (M t *ᵥ x)=P.matrix (r t) *ᵥ e x) ∧ ∀ t,(M t).rank=(P.matrix (r t)).rank := by
  obtain ⟨T,sur,value⟩ := model
  have dims : finrank k (Vec k (m+2))=finrank k (Vec k m × Vec k 2) := by simp [finrank_prod]
  let C := LinearEquiv.ofBijective T ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  have inject : Function.Injective L := by
    intro x y eq
    have h (z) : E (z,0)=L z := by rw [split,map_zero,add_zero]
    exact congrArg Prod.fst (E.injective ((h x).trans (eq.trans (h y).symm)))
  let A := C.toLinearMap.comp L
  have injA : Function.Injective A := C.injective.comp inject
  have sub := P.regularModRadical_space_unique hm minimum reg output A.range (by rw [LinearMap.finrank_range_of_inj injA,finrank_fin_fun])
    (by rintro _ ⟨x,rfl⟩; exact (value (L x)).symm.trans (van x))
  have zero (x) : (C (L x)).2=0 := show A x∈(LinearMap.snd k (Vec k m) (Vec k 2)).ker from sub ▸ A.mem_range_self x
  let J := (LinearMap.fst k (Vec k m) (Vec k 2)).comp (C.toLinearMap.comp L)
  let R := (LinearMap.snd k (Vec k m) (Vec k 2)).comp (C.toLinearMap.comp N)
  have ji : Function.Injective J := by
    intro x y eq
    exact inject (C.injective (Prod.ext eq ((zero x).trans (zero y).symm)))
  have rs : Function.Surjective R := by
    intro t
    obtain ⟨v,hv⟩ := C.surjective (0,t)
    obtain ⟨⟨x,s⟩,rfl⟩ := E.surjective v
    rw [split,map_add] at hv
    refine ⟨s,?_⟩
    change (C (N s)).2=t
    simpa only [Prod.snd_add,zero,zero_add] using congrArg Prod.snd hv
  let e := LinearEquiv.ofBijective J ⟨ji,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp ji⟩
  let r := LinearEquiv.ofBijective R ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr rs,rs⟩
  obtain ⟨d,dual⟩ := dual_action e
  have mat (t : Vec k 2) := dual (M t) (P.matrix (r t)) (sym t) ((P.sym₀.smul _).add (P.sym₁.smul _)) (fun x ↦
    (tangent t x).trans (P.model_tangentPolar hom C.toLinearMap value (zero x) (N t)))
  refine ⟨r,e,d,mat,fun t ↦ ?_⟩
  have ranges : (M t).mulVecLin.range.map d.toLinearMap=(P.matrix (r t)).mulVecLin.range := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨e x,(mat t x).symm⟩
    · rintro _ ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective v
      exact ⟨M t *ᵥ x,⟨x,rfl⟩,mat t x⟩
  rw [←finrank_range_mulVecLin,←finrank_range_mulVecLin,←ranges,d.finrank_map_eq]

theorem matrixRank_map {s n : ℕ} {E : Type} [Field E]
    (A : Matrix (Fin s) (Fin n) k) (ι : k →+* E) : (A.map ι).rank=A.rank := by
  obtain ⟨H,test⟩ := determinantFrame_rankTests A A.rank
  exact (test k E (RingHom.id k) ι (fun a _ ↦ by simp)).mp (by simp)

/-- Descending the pencil preserves its entire geometric rank function
up to a binary linear substitution. Its regular member and common kernel
are also realized over the original finite field. -/
theorem groundPencil [Fintype k] {N m : ℕ} (five : 5≤N) (positive : 0<m)
    (char : N<ringChar k) {F : Poly k (N+2)} (hom : F.IsHomogeneous 3)
    (eff : effective F=N+2) (P : Pencil (Alg k) N) (model : P.hasModel (geometric F))
    (floor : P.minRank 3) (stack : (stacked P.M₀ P.M₁).rank=m)
    (peak : ∃ t : Vec (Alg k) 2,t≠0 ∧ (P.matrix t).rank=m) :
    ∃ (Q : Pencil k N) (E : (Vec k N × Vec k 2) ≃ₗ[k] Vec k (N+2)),
      (∀ x t,eval (E (x,t)) F=quad (Q.matrix t) x+dot (fun i ↦ eval t (Q.b i)) x+eval t Q.C) ∧
      m+finrank k Q.commonRadical=N ∧
      (∃ s : Vec k 2,s≠0 ∧ (Q.matrix s).rank=m ∧ (Q.matrix s).mulVecLin.ker=Q.commonRadical) ∧
      ∃ r : Vec (Alg k) 2 ≃ₗ[Alg k] Vec (Alg k) 2, ∀ t,(geometricMember Q t).rank=(P.matrix (r t)).rank := by
  let ι := algebraMap k (Alg k)
  have nz (i : ℕ) (positive : 0 < i) (small : i < ringChar k) : (i:k)≠0 :=
    fun zero ↦ small.not_ge (Nat.le_of_dvd positive ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by omega)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by omega)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  obtain ⟨t,nt,rt⟩ := peak
  have kerP := kernel_of_peak P t (rt.trans stack.symm)
  have reg : P.regularModRadical := ⟨t,nt,fun x ↦ by
    change x∈(P.matrix t).mulVecLin.ker ↔ _
    rw [kerP,Pencil.commonRadical,Submodule.mem_iInf]
    rfl⟩
  obtain ⟨L,N',E,Q,split,value,polar,van,_⟩ := ground_tangent_pencil five F hom P model floor reg eff
  obtain ⟨J,coords,range⟩ := tangentFrame_baseChange_allWidths L N' E split
  obtain ⟨r,e,d,matrix,ranks⟩ := compare five (hom.map ι) P model floor reg
    (commonRadical_output P model ((effective_baseChange F).trans eff)) (geometricMap L) (geometricMap N') J coords
    (fun x ↦ van _ (range ▸ (geometricMap L).mem_range_self x)) (geometricMember Q)
    (fun _ ↦ ((Q.sym₀.map ι).smul _).add ((Q.sym₁.map ι).smul _)) (tangentPolar_baseChange_allWidths hom L N' Q polar)
  let A : Pencil (Alg k) N := ⟨Q.M₀.map ι,Q.M₁.map ι,Q.sym₀.map ι,Q.sym₁.map ι,
    fun i ↦ map ι (Q.b i),fun i ↦ (Q.bquad i).map ι,map ι Q.C,Q.cubic.map ι⟩
  have test (B : Pencil (Alg k) N) (x : Vec (Alg k) N) :
      x∈B.commonRadical ↔ ∀ u,B.matrix u *ᵥ x=0 := by
    rw [Pencil.commonRadical,Submodule.mem_iInf]; rfl
  have matchRadical : A.commonRadical.map e.toLinearMap=P.commonRadical := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      apply (test P _).mpr
      intro u
      obtain ⟨v,rfl⟩ := r.surjective u
      exact (matrix v x).symm.trans ((congrArg d ((test A x).mp hx v)).trans d.map_zero)
    intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    refine ⟨y,(test A y).mpr (fun u ↦ d.injective (?_ : d (A.matrix u *ᵥ y)=d 0)),rfl⟩
    exact (matrix u y).trans (((test P _).mp hx _).trans d.map_zero.symm)
  have rad : finrank (Alg k) A.commonRadical=finrank (Alg k) P.commonRadical :=
    (e.finrank_map_eq A.commonRadical).symm.trans (congrArg (fun S : Submodule (Alg k) _ ↦ finrank (Alg k) S) matchRadical)
  have eqStack : (stacked A.M₀ A.M₁).rank=(stacked Q.M₀ Q.M₁).rank := by
    change (stacked (Q.M₀.map ι) (Q.M₁.map ι)).rank=_
    rw [←stacked_map,matrixRank_map]
  have dimsA := stacked_rank_add_radical A
  have dimsP := stacked_rank_add_radical P
  have qStack : (stacked Q.M₀ Q.M₁).rank=m := by
    rw [eqStack,rad] at dimsA
    exact (Nat.add_right_cancel (dimsA.trans dimsP.symm)).trans stack
  have dimsQ := stacked_rank_add_radical Q
  rw [qStack] at dimsQ
  obtain ⟨v,rv⟩ := r.surjective t
  have atGround := Q.rankWitness_of_extension m (by
    rw [Cardinal.mk_fintype]
    exact_mod_cast (show m≤Fintype.card k from (by omega : m≤N).trans ((Nat.le_of_lt char).trans
      (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))))) v
    (show m≤(geometricMember Q v).rank by rw [ranks,rv,rt])
  obtain ⟨s,hs⟩ := atGround
  have dimS := (Q.matrix s).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dimS
  have kerLe := Submodule.finrank_mono (show Q.commonRadical≤(Q.matrix s).mulVecLin.ker from iInf_le _ _)
  have upper : (Q.matrix s).rank+finrank k Q.commonRadical≤m+finrank k Q.commonRadical :=
    (Nat.add_le_add_left kerLe _).trans_eq (dimS.trans dimsQ.symm)
  have exactRank : (Q.matrix s).rank=m := le_antisymm (Nat.le_of_add_le_add_right upper) hs
  refine ⟨Q,E,value,dimsQ,⟨s,?_,exactRank,kernel_of_peak Q s (exactRank.trans qStack.symm)⟩,r,ranks⟩
  intro zero
  simp [zero,Pencil.matrix] at hs
  omega

end DimensionGrowth.RegularRadical
