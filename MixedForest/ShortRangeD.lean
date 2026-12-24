import MixedForest.ShortSchedule
namespace MixedForest
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem extendBand (k : Nat) (h : eachBelow k (fun j => cycleTable 3 (6+j))=true)
    (hi : cycleTable 3 (6+k)=true) :
    eachBelow (k+1) (fun j => cycleTable 3 (6+j))=true := by
  change (cycleTable 3 (6+k) && eachBelow k (fun j => cycleTable 3 (6+j)))=true
  rw [Bool.and_eq_true]; exact ⟨hi,h⟩

private theorem band6 : cycleTable 3 6=true := by decide +kernel
private theorem band7 : cycleTable 3 7=true := by decide +kernel
private theorem band8 : cycleTable 3 8=true := by decide +kernel
private theorem band9 : cycleTable 3 9=true := by decide +kernel
private theorem band10 : cycleTable 3 10=true := by decide +kernel
private theorem band11 : cycleTable 3 11=true := by decide +kernel
private theorem band12 : cycleTable 3 12=true := by decide +kernel
private theorem band13 : cycleTable 3 13=true := by decide +kernel
private theorem band14 : cycleTable 3 14=true := by decide +kernel
private theorem band15 : cycleTable 3 15=true := by decide +kernel
private theorem band16 : cycleTable 3 16=true := by decide +kernel
private theorem band17 : cycleTable 3 17=true := by decide +kernel
private theorem band18 : cycleTable 3 18=true := by decide +kernel
private theorem band19 : cycleTable 3 19=true := by decide +kernel
private theorem band20 : cycleTable 3 20=true := by decide +kernel
private theorem band21 : cycleTable 3 21=true := by decide +kernel
private theorem band22 : cycleTable 3 22=true := by decide +kernel
private theorem band23 : cycleTable 3 23=true := by decide +kernel
private theorem band24 : cycleTable 3 24=true := by decide +kernel
private theorem band25 : cycleTable 3 25=true := by decide +kernel
private theorem band26 : cycleTable 3 26=true := by decide +kernel
private theorem band27 : cycleTable 3 27=true := by decide +kernel
private theorem band28 : cycleTable 3 28=true := by decide +kernel
private theorem band29 : cycleTable 3 29=true := by decide +kernel
private theorem band30 : cycleTable 3 30=true := by decide +kernel
private theorem band31 : cycleTable 3 31=true := by decide +kernel
private theorem band32 : cycleTable 3 32=true := by decide +kernel
private theorem band33 : cycleTable 3 33=true := by decide +kernel
private theorem band34 : cycleTable 3 34=true := by decide +kernel
private theorem band35 : cycleTable 3 35=true := by decide +kernel
private theorem band36 : cycleTable 3 36=true := by decide +kernel
private theorem band37 : cycleTable 3 37=true := by decide +kernel
private theorem band38 : cycleTable 3 38=true := by decide +kernel
private theorem band39 : cycleTable 3 39=true := by decide +kernel
private theorem band40 : cycleTable 3 40=true := by decide +kernel
private theorem band41 : cycleTable 3 41=true := by decide +kernel
private theorem band42 : cycleTable 3 42=true := by decide +kernel
private theorem band43 : cycleTable 3 43=true := by decide +kernel
private theorem band44 : cycleTable 3 44=true := by decide +kernel
private theorem band45 : cycleTable 3 45=true := by decide +kernel
private theorem band46 : cycleTable 3 46=true := by decide +kernel
private theorem band47 : cycleTable 3 47=true := by decide +kernel
private theorem band48 : cycleTable 3 48=true := by decide +kernel
private theorem band49 : cycleTable 3 49=true := by decide +kernel
private theorem band50 : cycleTable 3 50=true := by decide +kernel
private theorem band51 : cycleTable 3 51=true := by decide +kernel
private theorem band52 : cycleTable 3 52=true := by decide +kernel
private theorem band53 : cycleTable 3 53=true := by decide +kernel
private theorem band54 : cycleTable 3 54=true := by decide +kernel
private theorem band55 : cycleTable 3 55=true := by decide +kernel
private theorem band56 : cycleTable 3 56=true := by decide +kernel
private theorem band57 : cycleTable 3 57=true := by decide +kernel
private theorem band58 : cycleTable 3 58=true := by decide +kernel
private theorem band59 : cycleTable 3 59=true := by decide +kernel
private theorem band60 : cycleTable 3 60=true := by decide +kernel
private theorem band61 : cycleTable 3 61=true := by decide +kernel
private theorem band62 : cycleTable 3 62=true := by decide +kernel
private theorem band63 : cycleTable 3 63=true := by decide +kernel

theorem checkedShort3 : cycleTest 3=true := by
  have h0 : eachBelow 0 (fun j => cycleTable 3 (6+j))=true := rfl
  have h1 := extendBand 0 h0 band6
  have h2 := extendBand 1 h1 band7
  have h3 := extendBand 2 h2 band8
  have h4 := extendBand 3 h3 band9
  have h5 := extendBand 4 h4 band10
  have h6 := extendBand 5 h5 band11
  have h7 := extendBand 6 h6 band12
  have h8 := extendBand 7 h7 band13
  have h9 := extendBand 8 h8 band14
  have h10 := extendBand 9 h9 band15
  have h11 := extendBand 10 h10 band16
  have h12 := extendBand 11 h11 band17
  have h13 := extendBand 12 h12 band18
  have h14 := extendBand 13 h13 band19
  have h15 := extendBand 14 h14 band20
  have h16 := extendBand 15 h15 band21
  have h17 := extendBand 16 h16 band22
  have h18 := extendBand 17 h17 band23
  have h19 := extendBand 18 h18 band24
  have h20 := extendBand 19 h19 band25
  have h21 := extendBand 20 h20 band26
  have h22 := extendBand 21 h21 band27
  have h23 := extendBand 22 h22 band28
  have h24 := extendBand 23 h23 band29
  have h25 := extendBand 24 h24 band30
  have h26 := extendBand 25 h25 band31
  have h27 := extendBand 26 h26 band32
  have h28 := extendBand 27 h27 band33
  have h29 := extendBand 28 h28 band34
  have h30 := extendBand 29 h29 band35
  have h31 := extendBand 30 h30 band36
  have h32 := extendBand 31 h31 band37
  have h33 := extendBand 32 h32 band38
  have h34 := extendBand 33 h33 band39
  have h35 := extendBand 34 h34 band40
  have h36 := extendBand 35 h35 band41
  have h37 := extendBand 36 h36 band42
  have h38 := extendBand 37 h37 band43
  have h39 := extendBand 38 h38 band44
  have h40 := extendBand 39 h39 band45
  have h41 := extendBand 40 h40 band46
  have h42 := extendBand 41 h41 band47
  have h43 := extendBand 42 h42 band48
  have h44 := extendBand 43 h43 band49
  have h45 := extendBand 44 h44 band50
  have h46 := extendBand 45 h45 band51
  have h47 := extendBand 46 h46 band52
  have h48 := extendBand 47 h47 band53
  have h49 := extendBand 48 h48 band54
  have h50 := extendBand 49 h49 band55
  have h51 := extendBand 50 h50 band56
  have h52 := extendBand 51 h51 band57
  have h53 := extendBand 52 h52 band58
  have h54 := extendBand 53 h53 band59
  have h55 := extendBand 54 h54 band60
  have h56 := extendBand 55 h55 band61
  have h57 := extendBand 56 h56 band62
  have h58 := extendBand 57 h57 band63
  exact h58
end MixedForest
