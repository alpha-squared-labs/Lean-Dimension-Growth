/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGroundSpace
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentBaseChange
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentComparison
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankWitnessDescent
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation

/-! Recover the regular tangent pencil on the original residue field. -/

public noncomputable section
open Module MvPolynomial Matrix
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularPencil
variable {k : Type} [Field k] {m : ℕ}

private theorem ground_tangent_pencil (hm : 5≤m) [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (A : Pencil (Alg k) m) (model : A.hasModel (geometric F)) (minimum : A.minRank 3) (reg : A.regular) :
    ∃ (L : Vec k m →ₗ[k] Vec k (m+2)) (N : Vec k 2 →ₗ[k] Vec k (m+2))
      (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k (m+2)) (P : Pencil k m),
      (∀ x t, E (x,t)=L x+N t) ∧
      (∀ x t,eval (E (x,t)) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
      (∀ t x,quad (P.matrix t) x=eval (L x) (polar F (N t))) ∧
      (∀ x∈baseSpace L.range,eval x (geometric F)=0) ∧
      ∀ S : Submodule (Alg k) (Vec (Alg k) (m+2)), m≤finrank (Alg k) S →
        (∀ x∈S,eval x (geometric F)=0) → S=baseSpace L.range := by
  obtain ⟨S,dim,van,unique⟩ := groundSpace hm F A model minimum reg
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


private theorem compare (hm : 5≤m) [NeZero (2:k)] [NeZero (3:k)] {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (model : P.hasModel F) (minimum : P.minRank 3) (reg : P.regular)
    (L : Vec k m →ₗ[k] Vec k (m+2)) (N : Vec k 2 →ₗ[k] Vec k (m+2))
    (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k (m+2)) (split : ∀ x t,E (x,t)=L x+N t)
    (van : ∀ x,eval (L x) F=0) (M : Vec k 2 → Mat k m) (sym : ∀ t,(M t).IsSymm)
    (tangent : ∀ t x,quad (M t) x=eval (L x) (polar F (N t))) :
    ∃ r : Vec k 2 ≃ₗ[k] Vec k 2, ∀ t,(M t).rank=(P.matrix (r t)).rank := by
  obtain ⟨T,sur,value⟩ := model
  have dims : finrank k (Vec k (m+2))=finrank k (Vec k m × Vec k 2) := by simp [finrank_prod]
  let C := LinearEquiv.ofBijective T ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  have inject : Function.Injective L := by
    intro x y eq
    have h (z) : E (z,0)=L z := by rw [split,map_zero,add_zero]
    exact congrArg Prod.fst (E.injective ((h x).trans (eq.trans (h y).symm)))
  let A := C.toLinearMap.comp L
  have injA : Function.Injective A := C.injective.comp inject
  have sub := model_unique hm P reg minimum A.range (by rw [LinearMap.finrank_range_of_inj injA,finrank_fin_fun])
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
  refine ⟨r,fun t ↦ ?_⟩
  have mat := dual (M t) (P.matrix (r t)) (sym t) ((P.sym₀.smul _).add (P.sym₁.smul _)) (fun x ↦
    (tangent t x).trans (P.model_tangentPolar hom C.toLinearMap value (zero x) (N t)))
  have ranges : (M t).mulVecLin.range.map d.toLinearMap=(P.matrix (r t)).mulVecLin.range := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨e x,(mat x).symm⟩
    · rintro _ ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective v
      exact ⟨M t *ᵥ x,⟨x,rfl⟩,mat x⟩
  rw [←finrank_range_mulVecLin,←finrank_range_mulVecLin,←ranges,d.finrank_map_eq]

/-- The descended pencil has the same rank at every geometric normal
direction after an invertible binary change, and a regular ground member. -/
theorem groundPencil (hm : 5≤m) [Fintype k] {F : Poly k (m+2)} (char : m<ringChar k) (hom : F.IsHomogeneous 3)
    (P : Pencil (Alg k) m) (model : P.hasModel (geometric F)) (minimum : P.minRank 3) (reg : P.regular) :
    ∃ Q : Pencil k m,Q.hasModel F ∧ Q.regular ∧ Q.minRank 3 ∧
      ∃ r : Vec (Alg k) 2 ≃ₗ[Alg k] Vec (Alg k) 2, ∀ t,(geometricMember Q t).rank=(P.matrix (r t)).rank := by
  let ι := algebraMap k (Alg k)
  have nz (i : ℕ) (positive : 0 < i) (small : i < ringChar k) : (i:k)≠0 :=
    fun zero ↦ small.not_ge (Nat.le_of_dvd positive ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by omega)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by omega)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  obtain ⟨L,N,E,Q,split,value,polar,van,_⟩ := ground_tangent_pencil hm F hom P model minimum reg
  obtain ⟨J,coords,range⟩ := tangentFrame_baseChange_allWidths L N E split
  obtain ⟨r,ranks⟩ := compare hm (hom.map ι) P model minimum reg (geometricMap L) (geometricMap N) J coords
    (fun x ↦ van _ (range ▸ (geometricMap L).mem_range_self x)) (geometricMember Q)
    (fun _ ↦ ((Q.sym₀.map ι).smul _).add ((Q.sym₁.map ι).smul _)) (tangentPolar_baseChange_allWidths hom L N Q polar)
  refine ⟨Q,⟨E.symm.toLinearMap,E.symm.surjective,fun z ↦ ?_⟩,?_,?_,r,ranks⟩
  · exact (congrArg (fun w ↦ eval w F) (E.apply_symm_apply z)).symm.trans (value (E.symm z).1 (E.symm z).2)
  · obtain ⟨t,det⟩ := reg
    obtain ⟨v,rv⟩ := r.surjective t
    have peak : m≤(geometricMember Q v).rank := by rw [ranks,rv,rank_of_det_ne_zero det,Fintype.card_fin]
    obtain ⟨s,full⟩ := Q.rankWitness_of_extension m (by
      rw [Cardinal.mk_fintype]
      exact_mod_cast (show m≤Fintype.card k from (Nat.le_of_lt char).trans (Nat.le_of_dvd Fintype.card_pos
        ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k))))) v peak
    have onto := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (le_antisymm (Q.matrix s).rank_le_card_height (by simpa using full))
    exact ⟨s,((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp onto)).ne_zero⟩
  · intro s ns
    let t := extendVec ι s
    have nt : r t≠0 := r.map_ne_zero_iff.mpr (fun h ↦ ns (funext fun i ↦ ι.injective ((congrFun h i).trans ι.map_zero.symm)))
    have high := (minimum (r t) nt).trans_eq (ranks t).symm
    have eq : geometricMember Q t=(Q.matrix s).map ι := by
      ext i j
      change ι (s 0)*ι (Q.M₀ i j)+ι (s 1)*ι (Q.M₁ i j)=ι (s 0*Q.M₀ i j+s 1*Q.M₁ i j)
      rw [map_add,map_mul,map_mul]
    rw [eq,flagFrame_rank_iff_minor] at high
    obtain ⟨a,b,n⟩ := high
    exact (flagFrame_rank_iff_minor _ 3).mpr ⟨a,b,fun z ↦ n ((ι.map_det ((Q.matrix s).submatrix a b)).symm.trans ((congrArg ι z).trans ι.map_zero))⟩

/-- Lift the residue-field model from its eight effective variables to
the original coordinates at the same prime. -/
theorem residueModel (hm : 5≤m) [Fintype k] {n : ℕ} {F : Poly k n} (char : m<ringChar k) (geo : geoForm 3 F)
    (branch : pencilCase F m Pencil.regular) :
    ∃ Q : Pencil k m,Q.hasModel F ∧ Q.regular ∧ Q.minRank 3 ∧ ∀ t,t≠0 → 3≤(geometricMember Q t).rank := by
  obtain ⟨P,eff,model,low,reg⟩ := branch
  obtain ⟨G,L,J,split,eq,full,geoG⟩ := residueCubic_effectiveQuotient (by omega : 3<ringChar k) geo eff
  have onto : Function.Surjective L := fun v ↦ ⟨J v,split v⟩
  let D := geometricMap L
  have geom : geometric F=linearPullback D (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have size : finrank (Alg k) (Vec (Alg k) m × Vec (Alg k) 2)=(m+2) := by simp [finrank_prod]
  have frame : P.hasModel (geometric G) := (presents_effectiveQuotient_iff size D (geometricQuotient_surjective L onto)
    (fun x ↦ geom ▸ eval_linearPullback D x (geometric G)) ((effective_baseChange G).trans full) _).mp model
  obtain ⟨Q,⟨R,sur,val⟩,regQ,minQ,r,ranks⟩ := groundPencil hm char geoG.1 P frame low reg
  exact ⟨Q,⟨R.comp L,sur.comp onto,fun x ↦ (eq ▸ eval_linearPullback L x G).trans (val (L x))⟩,
    regQ,minQ,fun t nt ↦ (low _ (r.map_ne_zero_iff.mpr nt)).trans_eq (ranks t).symm⟩

end DimensionGrowth.RegularPencil
