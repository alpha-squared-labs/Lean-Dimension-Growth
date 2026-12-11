/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalTangentSpace
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundPencil
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentBaseChange
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentComparison
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankWitnessDescent
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import Mathlib.Algebra.MvPolynomial.Funext

/-! Descend the moving pencil over the actual field
of a finite residue cubic. An invertible binary change identifies all
geometric member ranks and a tangent change identifies the common kernels. -/

public noncomputable section
open Matrix Module MvPolynomial
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.MovingRadical
open RegularRadical
variable {k : Type} [Field k] {m : ℕ}

private theorem ground_tangent_pencil [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (A : Pencil (Alg k) m) (model : A.hasModel (geometric F)) (minimum : A.minRank 3) (peak : ∃ t,4≤(A.matrix t).rank ∧ ((A.matrix t).rank=4 → 0<finrank (Alg k) A.commonRadical)) (eff : effective F=m+2) :
    ∃ (L : Vec k m →ₗ[k] Vec k (m+2)) (N : Vec k 2 →ₗ[k] Vec k (m+2))
      (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k (m+2)) (P : Pencil k m),
      (∀ x t, E (x,t)=L x+N t) ∧
      (∀ x t,eval (E (x,t)) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
      (∀ t x,quad (P.matrix t) x=eval (L x) (polar F (N t))) ∧
      (∀ x∈baseSpace L.range,eval x (geometric F)=0) ∧
      ∀ S : Submodule (Alg k) (Vec (Alg k) (m+2)), m≤finrank (Alg k) S →
        (∀ x∈S,eval x (geometric F)=0) → S=baseSpace L.range := by
  obtain ⟨S,dim,van,unique⟩ := MovingRadical.groundSpace F A model minimum peak eff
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


private theorem compare [Infinite k] [NeZero (2:k)] [NeZero (3:k)] {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (model : P.hasModel F) (minimum : P.minRank 3) (peak : ∃ t,4≤(P.matrix t).rank ∧ ((P.matrix t).rank=4 → 0<finrank k P.commonRadical))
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
  obtain ⟨p,high,active⟩ := peak
  have sub := tangentSpace_unique P minimum ⟨p,high,fun four ↦ by
    obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (active four))
    exact ⟨w,hw,output w hw nw⟩⟩ A.range (by rw [LinearMap.finrank_range_of_inj injA,finrank_fin_fun])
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

/-- The same finite-field frame realizes the geometric rank bounds, the
common radical dimension and a maximal member over the ground field. -/
theorem groundPencil [Fintype k] {N r f : ℕ} (wide : 7≤N) (four : 4≤r)
    (degenerate : r+f<N) (active : r=4 → 0<f) (char : N<ringChar k)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (eff : effective F=N+2)
    (P : Pencil (Alg k) N) (model : P.hasModel (geometric F)) (minimum : P.minRank 3)
    (stack : (stacked P.M₀ P.M₁).rank=N-f) (peak : ∃ t : Vec (Alg k) 2,t≠0 ∧ (P.matrix t).rank=r)
    (maximum : ∀ t,(P.matrix t).rank≤r) :
    ∃ (Q : Pencil k N) (E : (Vec k N × Vec k 2) ≃ₗ[k] Vec k (N+2)),
      (∀ x t,eval (E (x,t)) F=quad (Q.matrix t) x+dot (fun i ↦ eval t (Q.b i)) x+eval t Q.C) ∧
      finrank k Q.commonRadical=f ∧ (∃ s : Vec k 2,s≠0 ∧ (Q.matrix s).rank=r) ∧
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember Q t).rank) ∧
      ∀ t : Vec (Alg k) 2,(geometricMember Q t).rank≤r := by
  let ι := algebraMap k (Alg k)
  have nz (i : ℕ) (positive : 0 < i) (small : i < ringChar k) : (i:k)≠0 :=
    fun zero ↦ small.not_ge (Nat.le_of_dvd positive ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by omega)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by omega)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  obtain ⟨t,nt,rt⟩ := peak
  have dimsP := stacked_rank_add_radical P
  rw [stack] at dimsP
  have dimP : finrank (Alg k) P.commonRadical=f := by omega
  have bigRank : ∃ u,4≤(P.matrix u).rank ∧ ((P.matrix u).rank=4 → 0<finrank (Alg k) P.commonRadical) :=
    ⟨t,rt ▸ four,fun h ↦ dimP ▸ active (rt.symm.trans h)⟩
  obtain ⟨L,N',E,Q,split,value,polar,van,_⟩ := ground_tangent_pencil F hom P model minimum bigRank eff
  obtain ⟨J,coords,range⟩ := tangentFrame_baseChange_allWidths L N' E split
  obtain ⟨param,e,d,matrix,ranks⟩ := compare (hom.map ι) P model minimum bigRank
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
      obtain ⟨v,rfl⟩ := param.surjective u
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
  have dimsQ := stacked_rank_add_radical Q
  rw [eqStack,rad,dimP] at dimsA
  have dimQ : finrank k Q.commonRadical=f := Nat.add_left_cancel (dimsQ.trans dimsA.symm)
  obtain ⟨v,rv⟩ := param.surjective t
  have fieldSize : r≤Fintype.card k := (by omega : r≤N).trans ((Nat.le_of_lt char).trans
    (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k))))
  obtain ⟨s,hs⟩ := Q.rankWitness_of_extension r (by rw [Cardinal.mk_fintype]; exact_mod_cast fieldSize) v
    (show r≤(geometricMember Q v).rank by rw [ranks,rv,rt])
  have upper (u : Vec (Alg k) 2) := (ranks u).le.trans (maximum _)
  have member (u : Vec k 2) : (geometricMember Q (extendVec ι u)).rank=(Q.matrix u).rank := by
    rw [show geometricMember Q (extendVec ι u)=(Q.matrix u).map ι from by
      ext i j
      change ι (u 0)*ι (Q.M₀ i j)+ι (u 1)*ι (Q.M₁ i j)=ι (u 0*Q.M₀ i j+u 1*Q.M₁ i j)
      rw [map_add,map_mul,map_mul]]
    exact matrixRank_map _ _
  have ns : s≠0 := by
    rintro rfl
    simp [Pencil.matrix] at hs
    omega
  refine ⟨Q,E,value,dimQ,⟨s,ns,le_antisymm ((member s) ▸ upper (extendVec ι s)) hs⟩,?_,upper⟩
  exact fun u nz ↦ (minimum _ (param.map_ne_zero_iff.mpr nz)).trans_eq (ranks u).symm

end DimensionGrowth.MovingRadical
