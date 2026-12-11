/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalDimensions
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundSpace
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! The unique tangent space for the count for pencils with moving radicals, including the moving pencils
of generic rank four with active common radical. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)]

/-- A rank-five member excludes a competing tangent space by isotropy. At
rank four its radical is contained in the tangent intersection, and the
binary output of a nonzero common radical vector excludes that space. -/
theorem tangentSpace_unique {N : ℕ} (P : Pencil k N) (minimum : P.minRank 3)
    (peak : ∃ p,4≤(P.matrix p).rank ∧ ((P.matrix p).rank=4 →
      ∃ w∈P.commonRadical,(∑ i,w i • P.b i)≠0)) (U : Submodule k (Vec k N × Vec k 2))
    (large : N≤finrank k U) (van : ∀ z∈U, quad (P.matrix z.2) z.1+dot (fun i ↦ eval z.2 (P.b i)) z.1+eval z.2 P.C=0) :
    U=(LinearMap.snd k (Vec k N) (Vec k 2)).ker := by
  let projection := (LinearMap.snd k (Vec k N) (Vec k 2)).comp U.subtype
  let A := (LinearMap.fst k (Vec k N) (Vec k 2)).comp (U.subtype.comp projection.ker.subtype)
  let W := A.range
  have inj : Function.Injective A := by
    intro x y eq
    exact Subtype.ext (Subtype.ext (Prod.ext eq (x.property.trans y.property.symm)))
  have wd : finrank k W=finrank k projection.ker := LinearMap.finrank_range_of_inj inj
  have member (x : Vec k N) : x∈W ↔ (x,(0:Vec k 2))∈U := by
    constructor
    · rintro ⟨z,rfl⟩
      exact (show (A z,(0:Vec k 2))=z.val.val from Prod.ext rfl z.property.symm) ▸ z.val.property
    · exact fun hx ↦ ⟨⟨⟨(x,0),hx⟩,rfl⟩,rfl⟩
  have bound (t : Vec k 2) (ht : t∈projection.range) :=
    isotropicSpace_radical_dimension (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)) W
      (fun x hx ↦ by
        obtain ⟨v,rfl⟩ := ht
        exact P.tangent_isotropic van (x:=v.val.1) (t:=v.val.2) v.property ((member x).mp hx))
  have dims := projection.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le projection.range
  rw [finrank_fin_fun] at cap
  have radicalDim (p : Vec k 2) : (P.matrix p).rank+finrank k (P.matrix p).mulVecLin.ker=N := by
    simpa only [finrank_range_mulVecLin,finrank_fin_fun] using (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  have meet (p : Vec k 2) : finrank k (W ⊓ (P.matrix p).mulVecLin.ker : Submodule k (Vec k N))≤
      finrank k (P.matrix p).mulVecLin.ker := Submodule.finrank_mono inf_le_right
  have nr : projection.range=⊥ := by
    by_contra nontrivial
    obtain ⟨t,ht,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nontrivial
    have dimN : finrank k projection.range=2 := by
      have := minimum t nt
      have := radicalDim t
      have := bound t ht
      have := meet t
      omega
    have sur := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [dimN,finrank_fin_fun]))
    obtain ⟨p,rank,active⟩ := peak
    have pbound := bound p (LinearMap.range_eq_top.mpr sur ▸ Submodule.mem_top)
    have dimRad := radicalDim p
    have upper := meet p
    obtain ⟨w,rad,visible⟩ := active (by omega)
    have size : finrank k (P.matrix p).mulVecLin.ker ≤
        finrank k (W ⊓ (P.matrix p).mulVecLin.ker : Submodule k (Vec k N)) := by omega
    have incl : (P.matrix p).mulVecLin.ker≤W := inf_eq_right.mp (Submodule.eq_of_le_of_finrank_le inf_le_right size)
    have all : ∀ q : Vec k 2,w∈(P.matrix q).mulVecLin.ker := by simpa only [Pencil.commonRadical,Submodule.mem_iInf] using rad
    apply visible
    apply P.tangent_output_zero van _ ((member w).mp (incl (all p))) rad
    intro q
    obtain ⟨v,hv⟩ := sur q
    exact ⟨v.val.1,(show (v.val.1,q)=v.val from Prod.ext rfl hv.symm) ▸ v.property⟩
  have inside : U≤(LinearMap.snd k (Vec k N) (Vec k 2)).ker := fun z hz ↦
    (Submodule.mem_bot k).mp (nr ▸ projection.mem_range_self ⟨z,hz⟩)
  apply Submodule.eq_of_le_of_finrank_le inside
  have d := (LinearMap.snd k (Vec k N) (Vec k 2)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr Prod.snd_surjective,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun] at d
  omega

variable {m : ℕ}

/-- The tangent subspace in the given coordinates of the essential quotient. -/
theorem containedSpace (F : Poly k (m+2)) (P : Pencil k m)
    (model : P.hasModel F) (minimum : P.minRank 3) (peak : ∃ t,4≤(P.matrix t).rank ∧ ((P.matrix t).rank=4 → 0<finrank k P.commonRadical)) (eff : effective F=m+2) :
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
  have output := RegularRadical.commonRadical_output P ⟨R,sur,value⟩ eff
  obtain ⟨p,high,active⟩ := peak
  have eq := tangentSpace_unique P minimum ⟨p,high,fun four ↦ by
    obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (active four))
    exact ⟨w,hw,output w hw nw⟩⟩ (U.map e.toLinearMap) (large.trans_eq (e.finrank_map_eq U).symm)
    (by rintro _ ⟨x,hx,rfl⟩; exact (value x).symm.trans (van x hx))
  have sub : U≤N.ker := fun x hx ↦ show e x∈(LinearMap.snd k (Vec k m) (Vec k 2)).ker from eq ▸ ⟨x,hx,rfl⟩
  exact Submodule.eq_of_le_of_finrank_le sub (by omega)

omit [Infinite k] in
theorem groundSpace [IsGalois k (Alg k)] (F : Poly k (m+2)) (P : Pencil (Alg k) m)
    (model : P.hasModel (geometric F)) (minimum : P.minRank 3) (peak : ∃ t,4≤(P.matrix t).rank ∧ ((P.matrix t).rank=4 → 0<finrank (Alg k) P.commonRadical)) (eff : effective F=m+2) :
    ∃ S : Submodule k (Vec k (m+2)),finrank k S=m ∧ (∀ x∈baseSpace S,eval x (geometric F)=0) ∧
      ∀ U : Submodule (Alg k) (Vec (Alg k) (m+2)),m≤finrank (Alg k) U → (∀ x∈U,eval x (geometric F)=0) → U=baseSpace S := by
  let ι := algebraMap k (Alg k)
  have : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  obtain ⟨T,dim,van,unique⟩ := containedSpace (geometric F) P model minimum peak ((effective_baseChange F).trans eff)
  have desc : baseSpace (planeFieldPoints k T)=T := by
    apply baseSpace_of_galoisStable; intro σ
    apply congrArg SetLike.coe (unique (geometricPlaneAction (m+2) σ T) (by rw [geometricPlaneAction_finrank,dim]) ?_)
    rintro _ ⟨x,hx,rfl⟩
    change eval (extendVec σ.toRingHom x) (geometric F)=0
    rw [geometricAut_eval,van x hx,map_zero]
  exact ⟨_,by rw [←baseSpace_finrank,desc,dim],by simpa only [desc] using van,fun U hi on ↦ (unique U hi on).trans desc.symm⟩

end DimensionGrowth.MovingRadical
