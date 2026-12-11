/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootGroundPencil
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayCompatibleScales
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentBaseChange
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilSplitModelExtension
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperIntersection
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeQuadraticEvaluation
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian

/-! The rank-four ray with silent radical twist in the ten-variable
shared-root pencil is excluded by the original radical factors. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
open MovingEightPair

/-- A hyperplane restriction having the same rank as the original
form has its radical in the original radical. -/
private theorem restrictedRadical_le_of_sameRank {k : Type} [Field k] {n : ℕ} (Q : Mat k n)
    {S T : Submodule k (Vec k n)} (sub : S≤T)
    (same : finrank k S-finrank k (restrictedMatrixRadical Q S) =
      finrank k T-finrank k (restrictedMatrixRadical Q T)) :
    restrictedMatrixRadical Q S ≤ restrictedMatrixRadical Q T := by
  let U := restrictedMatrixRadical Q T
  let A := restrictedMatrixRadical Q S
  have inside : U≤T := inf_le_left
  have aS : A≤S := inf_le_left
  have inc : U⊓S≤A := fun x hx ↦ (mem_restrictedMatrixRadical ..).mpr
    ⟨hx.2,fun z hz ↦ ((mem_restrictedMatrixRadical ..).mp hx.1).2 z (sub hz)⟩
  have dim := U.finrank_sup_add_finrank_inf_eq S
  have bound := Submodule.finrank_mono (sup_le inside sub)
  have u := Submodule.finrank_mono inside
  have a := Submodule.finrank_mono aS
  change finrank k S-finrank k A=finrank k T-finrank k U at same
  change A≤U
  rw [←Submodule.eq_of_le_of_finrank_le inc (by omega)]
  exact inf_le_left

theorem quadricSharedRoot_rankFour_deletedRay {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    [NeZero (2:Alg k)] (size : 3≤Fintype.card k) {F : Poly k 10} (hom : F.IsHomogeneous 3)
    {A S : Submodule (Alg k) (Vec (Alg k) 10)} {H : Submodule k (Vec k 10)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 4) (width : finrank (Alg k) S+3=10)
    (L : Vec k 8 →ₗ[k] Vec k 10) (N : Vec k 2 →ₗ[k] Vec k 10)
    (J : (Vec k 8 × Vec k 2) ≃ₗ[k] Vec k 10) (P : Pencil k 8)
    (frame : ∀ x t,J (x,t)=L x+N t) (mask : ∀ x t,J (x,t)∈H ↔ t 0=0)
    (model : ∀ x t,eval (J (x,t)) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (diag : ∀ t x,quad (P.matrix t) x=eval (L x) (polar F (N t))) (sub : S≤baseSpace L.range)
    (q : Vec k 2) (off : q 0≠0) (rank : (P.matrix q).rank=4)
    (silent : Pencil.radicalRestriction (P.matrix q) (fun i ↦ eval q (P.b i))=0) :
    ¬geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) 4) (J (0,q)) := by
  classical
  let K := Alg k
  let η := algebraMap k K
  let G := geometric F
  let t := extendVec η q
  let p := (geometricMap N) t
  let V := baseSpace L.range
  let W := V ⊔ K ∙ p
  let P' := P.mapCoefficients η
  let M := P'.matrix t
  let b := fun i ↦ eval t (P'.b i)
  let Q := hessian G p
  let ghom : G.IsHomogeneous 3 := hom.map η
  obtain ⟨I,split,range⟩ := tangentFrame_baseChange_allWidths L N J frame
  have rangeV : (geometricMap L).range=V := range
  have tangent (x : Vec K 8) : I (x,0)=geometricMap L x := by rw [split,map_zero,add_zero]
  have inj : Function.Injective (geometricMap L) := fun x y h ↦
    congrArg Prod.fst (I.injective ((tangent x).trans (h.trans (tangent y).symm)))
  have dimV : finrank K V=8 := rangeV ▸ ((LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun K))
  have lift : extendVec η (J (0,q))=p := by rw [frame,map_zero,zero_add]; exact (geometricQuotient_extendVec N q).symm
  have outside : p∉baseSpace H := by
    intro hp
    have member : J (0,q)∈planeFieldPoints k (baseSpace H) := by
      change extendVec η (J (0,q))∈baseSpace H
      rwa [lift]
    have equiv : planeFieldPoints k (baseSpace H)=H := planeFieldPoints_extension H
    exact off ((mask 0 q).mp (equiv ▸ member))
  have VH : V≤baseSpace H := Submodule.span_mono (Set.image_mono (show L.range≤H from by
    rintro _ ⟨x,rfl⟩; have h := (mask x 0).mpr rfl; rwa [frame,map_zero,add_zero] at h))
  have pW : p∈W := (le_sup_right : K ∙ p≤W) (Submodule.mem_span_singleton_self p)
  have dimW : finrank K W+1=10 := by
    rw [show finrank K W=finrank K V+1 from Submodule.finrank_sup_span_singleton (fun h ↦ outside (VH h)),dimV]
  have Rad : restrictedMatrixRadical Q S=A := offCentre_restrictedRadical ghom flag outside
  have dimA : finrank K A=3 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := flag
    change finrank (Alg k) A=3
    omega
  have dimS : finrank K S=7 := by
    change finrank (Alg k) S=7
    omega
  have mapped : M=(P.matrix q).map η := by
    ext i j
    change η (q 0)*η (P.M₀ i j)+η (q 1)*η (P.M₁ i j)=η (q 0*P.M₀ i j+q 1*P.M₁ i j)
    simp only [map_add,map_mul]
  have rankM : M.rank=4 := by rw [mapped,RegularRadical.matrixRank_map,rank]
  have sym : M.IsSymm := (P'.sym₀.smul _).add (P'.sym₁.smul _)
  have diag' (x : Vec K 8) : quad M x=eval (geometricMap L x) (polar G p) :=
    tangentPolar_baseChange_allWidths hom L N P diag t x
  have rankV := quadraticPolarFrame_rank ghom (geometricMap L) inj p M sym diag'
  rw [rangeV,rankM] at rankV
  change 4=finrank K V-finrank K (restrictedMatrixRadical Q V) at rankV
  have killA : A≤restrictedMatrixRadical Q V := by
    rw [←Rad]
    apply restrictedRadical_le_of_sameRank Q sub
    change finrank K S-finrank K (restrictedMatrixRadical Q S)=finrank K V-finrank K (restrictedMatrixRadical Q V)
    rw [Rad,←rankV,dimA,dimS]
  let first : Vec K 10 →ₗ[K] Vec K 8 := (LinearMap.fst K (Vec K 8) (Vec K 2)).comp I.symm.toLinearMap
  have read (x : Vec K 8) : first (geometricMap L x)=x := by
    rw [←tangent x]; exact congrArg Prod.fst (I.symm_apply_apply (x,0))
  have test (z : Vec K 10) (hz : z∈V) : z ⬝ᵥ Q *ᵥ z=2*((first.toMatrix' *ᵥ z) ⬝ᵥ M *ᵥ (first.toMatrix' *ᵥ z)) := by
    obtain ⟨x,rfl⟩ : z∈(geometricMap L).range := rangeV.symm ▸ hz
    rw [first.toMatrix'_mulVec,read]
    change quad (hessian G p) (geometricMap L x)=2*quad M x
    rw [←cubicHessianMap_apply ghom]
    change quad (quadricHessian K 10 (polar G p)) (geometricMap L x)=2*quad M x
    rw [(quadricHessian_spec (cubicPolar_homogeneous ghom p)).2.2,←diag']
  have mkill (u : Vec K 8) (hu : geometricMap L u∈A) : M *ᵥ u=0 := by
    have h := (mem_restrictedMatrixRadical ..).mp (killA hu)
    funext i
    let x : Vec K 8 := Pi.single i (1:K)
    have hx : geometricMap L x∈V := rangeV ▸ (geometricMap L).mem_range_self x
    have pair := polarize_restricted_quadratic Q (hessian_isSymm G p) V first.toMatrix' M sym 2 test
      (geometricMap L x) hx (geometricMap L u) h.1
    have vanish : geometricMap L x ⬝ᵥ Q *ᵥ geometricMap L u=0 := h.2 _ hx
    rw [first.toMatrix'_mulVec,first.toMatrix'_mulVec,read,read,vanish] at pair
    change (M *ᵥ u) i=0
    have zero := (mul_eq_zero.mp pair.symm).resolve_left (NeZero.ne (2:K))
    simpa [x] using zero
  have silent' (u : Vec k 8) (hu : P.matrix q *ᵥ u=0) : dot (fun i ↦ eval q (P.b i)) u=0 :=
    congrArg (fun f : Dual k (P.matrix q).mulVecLin.ker ↦ f ⟨u,hu⟩) silent
  obtain ⟨a,ha⟩ := (endpointQuadratic_compatibility_iff (P.matrix q) ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp silent'
  have image : M *ᵥ extendVec η a=b := by
    rw [mapped]
    funext i
    change ((P.matrix q).map η *ᵥ extendVec η a) i=eval (extendVec η q) (MvPolynomial.map η (P.b i))
    exact (η.map_mulVec (P.matrix q) a i).symm.trans ((congrArg η (congrFun ha i)).trans
      ((eval_map ..).trans (eval₂_comp η q _).symm).symm)
  let E := J.toLinearMap.comp (splitEndpointCoordinates k 8 2).toLinearMap
  let R := linearPullback E F
  have base (z : Vec k (8+2)) : eval z R=quad (P.matrix (back (m:=8) z)) (front (n:=2) z)+
      dot (fun i ↦ eval (back (m:=8) z) (P.b i)) (front (n:=2) z)+eval (back (m:=8) z) P.C := by
    exact (eval_linearPullback E z F).trans (model (front (n:=2) z) (back (m:=8) z))
  have extE : geometricMap E=I.toLinearMap.comp (splitEndpointCoordinates K 8 2).toLinearMap := by
    apply (Pi.basisFun K (Fin 10)).ext
    intro i
    have liftAxis : extendVec η (Pi.single i (1:k))=Pi.single i (1:K) := by
      funext j; by_cases h : i=j <;> simp [extendVec,h]
    rw [Pi.basisFun_apply,←liftAxis,geometricQuotient_extendVec]
    change extendVec η (J (front (m:=8) (n:=2) (Pi.single i (1:k)),back (m:=8) (n:=2) (Pi.single i (1:k)))) =
      I (extendVec η (front (m:=8) (n:=2) (Pi.single i (1:k))),extendVec η (back (m:=8) (n:=2) (Pi.single i (1:k))))
    rw [frame,split,geometricQuotient_extendVec,geometricQuotient_extendVec]
    funext j; exact η.map_add _ _
  have geomModel (x : Vec K 8) (r : Vec K 2) : eval (I (x,r)) G=
      quad (P'.matrix r) x+dot (fun i ↦ eval r (P'.b i)) x+eval r P'.C := by
    have h := P.splitModel_baseChange size (homogeneous_linearPullback E hom) base η (Fin.append x r)
    rw [show map η R=_ from linearPullback_baseChange η E F,eval_linearPullback] at h
    change eval (geometricMap E (Fin.append x r)) G=_ at h
    rw [extE] at h
    have frontEq : front (Fin.append x r)=x := funext (Fin.append_left x r)
    have backEq : back (Fin.append x r)=r := funext (Fin.append_right x r)
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,show splitEndpointCoordinates K 8 2 (Fin.append x r)=
      (front (Fin.append x r),back (Fin.append x r)) from rfl,frontEq,backEq] using h
  have factors (d : Vec K 10) (hd : d∈A) : ∀ z∈W,eval z (polar G d)=0 := by
    have dV : d∈V := ((mem_restrictedMatrixRadical ..).mp (killA hd)).1
    obtain ⟨u,rfl⟩ : d∈(geometricMap L).range := rangeV.symm ▸ dV
    have zero := mkill u hd
    have annih : dot b u=0 := (endpointQuadratic_compatibility_iff M sym b).mpr ⟨_,image⟩ u zero
    apply translationOnSubspace_polar ghom W
    intro z hz
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨x,rfl⟩ : v∈(geometricMap L).range := rangeV.symm ▸ hv
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have value : I (x,s • t)=geometricMap L x+s • p := by rw [split,map_smul]
    have shifted : I (x+u,s • t)=geometricMap L x+s • p+geometricMap L u := by rw [split,map_add,map_smul];change _+_+s • p=_;abel
    have coeff : P'.matrix (s • t)=s • M := by
      simp only [Pencil.matrix,M,Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]
    have lin : (fun i ↦ eval (s • t) (P'.b i))=s^2 • b := funext fun i ↦ (P'.bquad i).eval_smul s t
    rw [←shifted,←value,geomModel,geomModel,coeff,lin]
    have qzero : (s • M) *ᵥ u=0 := by rw [smul_mulVec,zero,smul_zero]
    have zs := quad_translate (s • M) (sym.smul _) x u 1
    rw [one_smul,qzero,show quad (s • M) u=0 from by
      change u ⬝ᵥ (s • M) *ᵥ u=0; rw [qzero,dotProduct_zero]] at zs
    have qeq : quad (s • M) (x+u)=quad (s • M) x := by simpa [dot] using zs
    rw [qeq,show dot (s^2 • b) (x+u)=dot (s^2 • b) x+dot (s^2 • b) u from dotProduct_add ..,
      show dot (s^2 • b) u=0 from by change (s^2 • b) ⬝ᵥ u=0;rw [smul_dotProduct,show b ⬝ᵥ u=0 from annih,smul_zero],add_zero]
  intro hp
  change extendVec η (J (0,q))∈quadricEndpointOpen G A (baseSpace H) 4 at hp
  rw [lift] at hp
  exact hp.2 W rfl dimA dimW (fun eq ↦ outside (eq ▸ pW)) factors (AlgEquiv.refl : K ≃ₐ[k] K)
    ⟨p,pW,rfl⟩

end DimensionGrowth
