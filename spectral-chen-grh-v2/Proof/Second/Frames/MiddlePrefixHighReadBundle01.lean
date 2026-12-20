import Second.Frames.MiddlePrefixHighData08
import Second.Frames.MiddlePrefixHighData09
import Second.Frames.MiddlePrefixHighData10
import Second.Frames.MiddlePrefixHighData11
import Second.Frames.MiddlePrefixHighData12
import Second.Frames.MiddlePrefixHighData13
import Second.Frames.MiddlePrefixHighData14
import Second.Frames.MiddlePrefixHighData15
import Second.Frames.MiddlePrefixHighReadBundle00
namespace Second.Frames.MiddlePrefixHigh
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000


theorem seed192_valid : seed192.valid := by
  have h : seed192=block191.getLastD seed191 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed191_valid checked191_ordinary
theorem checked192_ordinary : PrefixTicket.check seed192 block192=true := PrefixTicket.fastVectorCheck_implies checked192
theorem block192_valid : ∀ r∈block192,r.valid := PrefixTicket.checked_valid seed192_valid checked192_ordinary

theorem seed193_valid : seed193.valid := by
  have h : seed193=block192.getLastD seed192 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed192_valid checked192_ordinary
theorem checked193_ordinary : PrefixTicket.check seed193 block193=true := PrefixTicket.fastVectorCheck_implies checked193
theorem block193_valid : ∀ r∈block193,r.valid := PrefixTicket.checked_valid seed193_valid checked193_ordinary

theorem seed194_valid : seed194.valid := by
  have h : seed194=block193.getLastD seed193 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed193_valid checked193_ordinary
theorem checked194_ordinary : PrefixTicket.check seed194 block194=true := PrefixTicket.fastVectorCheck_implies checked194
theorem block194_valid : ∀ r∈block194,r.valid := PrefixTicket.checked_valid seed194_valid checked194_ordinary

theorem seed195_valid : seed195.valid := by
  have h : seed195=block194.getLastD seed194 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed194_valid checked194_ordinary
theorem checked195_ordinary : PrefixTicket.check seed195 block195=true := PrefixTicket.fastVectorCheck_implies checked195
theorem block195_valid : ∀ r∈block195,r.valid := PrefixTicket.checked_valid seed195_valid checked195_ordinary

theorem seed196_valid : seed196.valid := by
  have h : seed196=block195.getLastD seed195 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed195_valid checked195_ordinary
theorem checked196_ordinary : PrefixTicket.check seed196 block196=true := PrefixTicket.fastVectorCheck_implies checked196
theorem block196_valid : ∀ r∈block196,r.valid := PrefixTicket.checked_valid seed196_valid checked196_ordinary

theorem seed197_valid : seed197.valid := by
  have h : seed197=block196.getLastD seed196 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed196_valid checked196_ordinary
theorem checked197_ordinary : PrefixTicket.check seed197 block197=true := PrefixTicket.fastVectorCheck_implies checked197
theorem block197_valid : ∀ r∈block197,r.valid := PrefixTicket.checked_valid seed197_valid checked197_ordinary

theorem seed198_valid : seed198.valid := by
  have h : seed198=block197.getLastD seed197 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed197_valid checked197_ordinary
theorem checked198_ordinary : PrefixTicket.check seed198 block198=true := PrefixTicket.fastVectorCheck_implies checked198
theorem block198_valid : ∀ r∈block198,r.valid := PrefixTicket.checked_valid seed198_valid checked198_ordinary

theorem seed199_valid : seed199.valid := by
  have h : seed199=block198.getLastD seed198 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed198_valid checked198_ordinary
theorem checked199_ordinary : PrefixTicket.check seed199 block199=true := PrefixTicket.fastVectorCheck_implies checked199
theorem block199_valid : ∀ r∈block199,r.valid := PrefixTicket.checked_valid seed199_valid checked199_ordinary

theorem seed200_valid : seed200.valid := by
  have h : seed200=block199.getLastD seed199 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed199_valid checked199_ordinary
theorem checked200_ordinary : PrefixTicket.check seed200 block200=true := PrefixTicket.fastVectorCheck_implies checked200
theorem block200_valid : ∀ r∈block200,r.valid := PrefixTicket.checked_valid seed200_valid checked200_ordinary

theorem seed201_valid : seed201.valid := by
  have h : seed201=block200.getLastD seed200 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed200_valid checked200_ordinary
theorem checked201_ordinary : PrefixTicket.check seed201 block201=true := PrefixTicket.fastVectorCheck_implies checked201
theorem block201_valid : ∀ r∈block201,r.valid := PrefixTicket.checked_valid seed201_valid checked201_ordinary

theorem seed202_valid : seed202.valid := by
  have h : seed202=block201.getLastD seed201 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed201_valid checked201_ordinary
theorem checked202_ordinary : PrefixTicket.check seed202 block202=true := PrefixTicket.fastVectorCheck_implies checked202
theorem block202_valid : ∀ r∈block202,r.valid := PrefixTicket.checked_valid seed202_valid checked202_ordinary

theorem seed203_valid : seed203.valid := by
  have h : seed203=block202.getLastD seed202 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed202_valid checked202_ordinary
theorem checked203_ordinary : PrefixTicket.check seed203 block203=true := PrefixTicket.fastVectorCheck_implies checked203
theorem block203_valid : ∀ r∈block203,r.valid := PrefixTicket.checked_valid seed203_valid checked203_ordinary

theorem seed204_valid : seed204.valid := by
  have h : seed204=block203.getLastD seed203 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed203_valid checked203_ordinary
theorem checked204_ordinary : PrefixTicket.check seed204 block204=true := PrefixTicket.fastVectorCheck_implies checked204
theorem block204_valid : ∀ r∈block204,r.valid := PrefixTicket.checked_valid seed204_valid checked204_ordinary

theorem seed205_valid : seed205.valid := by
  have h : seed205=block204.getLastD seed204 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed204_valid checked204_ordinary
theorem checked205_ordinary : PrefixTicket.check seed205 block205=true := PrefixTicket.fastVectorCheck_implies checked205
theorem block205_valid : ∀ r∈block205,r.valid := PrefixTicket.checked_valid seed205_valid checked205_ordinary

theorem seed206_valid : seed206.valid := by
  have h : seed206=block205.getLastD seed205 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed205_valid checked205_ordinary
theorem checked206_ordinary : PrefixTicket.check seed206 block206=true := PrefixTicket.fastVectorCheck_implies checked206
theorem block206_valid : ∀ r∈block206,r.valid := PrefixTicket.checked_valid seed206_valid checked206_ordinary

theorem seed207_valid : seed207.valid := by
  have h : seed207=block206.getLastD seed206 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed206_valid checked206_ordinary
theorem checked207_ordinary : PrefixTicket.check seed207 block207=true := PrefixTicket.fastVectorCheck_implies checked207
theorem block207_valid : ∀ r∈block207,r.valid := PrefixTicket.checked_valid seed207_valid checked207_ordinary

theorem seed208_valid : seed208.valid := by
  have h : seed208=block207.getLastD seed207 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed207_valid checked207_ordinary
theorem checked208_ordinary : PrefixTicket.check seed208 block208=true := PrefixTicket.fastVectorCheck_implies checked208
theorem block208_valid : ∀ r∈block208,r.valid := PrefixTicket.checked_valid seed208_valid checked208_ordinary

theorem seed209_valid : seed209.valid := by
  have h : seed209=block208.getLastD seed208 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed208_valid checked208_ordinary
theorem checked209_ordinary : PrefixTicket.check seed209 block209=true := PrefixTicket.fastVectorCheck_implies checked209
theorem block209_valid : ∀ r∈block209,r.valid := PrefixTicket.checked_valid seed209_valid checked209_ordinary

theorem seed210_valid : seed210.valid := by
  have h : seed210=block209.getLastD seed209 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed209_valid checked209_ordinary
theorem checked210_ordinary : PrefixTicket.check seed210 block210=true := PrefixTicket.fastVectorCheck_implies checked210
theorem block210_valid : ∀ r∈block210,r.valid := PrefixTicket.checked_valid seed210_valid checked210_ordinary

theorem seed211_valid : seed211.valid := by
  have h : seed211=block210.getLastD seed210 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed210_valid checked210_ordinary
theorem checked211_ordinary : PrefixTicket.check seed211 block211=true := PrefixTicket.fastVectorCheck_implies checked211
theorem block211_valid : ∀ r∈block211,r.valid := PrefixTicket.checked_valid seed211_valid checked211_ordinary

theorem seed212_valid : seed212.valid := by
  have h : seed212=block211.getLastD seed211 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed211_valid checked211_ordinary
theorem checked212_ordinary : PrefixTicket.check seed212 block212=true := PrefixTicket.fastVectorCheck_implies checked212
theorem block212_valid : ∀ r∈block212,r.valid := PrefixTicket.checked_valid seed212_valid checked212_ordinary

theorem seed213_valid : seed213.valid := by
  have h : seed213=block212.getLastD seed212 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed212_valid checked212_ordinary
theorem checked213_ordinary : PrefixTicket.check seed213 block213=true := PrefixTicket.fastVectorCheck_implies checked213
theorem block213_valid : ∀ r∈block213,r.valid := PrefixTicket.checked_valid seed213_valid checked213_ordinary

theorem seed214_valid : seed214.valid := by
  have h : seed214=block213.getLastD seed213 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed213_valid checked213_ordinary
theorem checked214_ordinary : PrefixTicket.check seed214 block214=true := PrefixTicket.fastVectorCheck_implies checked214
theorem block214_valid : ∀ r∈block214,r.valid := PrefixTicket.checked_valid seed214_valid checked214_ordinary

theorem seed215_valid : seed215.valid := by
  have h : seed215=block214.getLastD seed214 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed214_valid checked214_ordinary
theorem checked215_ordinary : PrefixTicket.check seed215 block215=true := PrefixTicket.fastVectorCheck_implies checked215
theorem block215_valid : ∀ r∈block215,r.valid := PrefixTicket.checked_valid seed215_valid checked215_ordinary

def group08 : List PrefixTicket := (block192 ++ (block193 ++ (block194 ++ (block195 ++ (block196 ++ (block197 ++ (block198 ++ (block199 ++ (block200 ++ (block201 ++ (block202 ++ (block203 ++ (block204 ++ (block205 ++ (block206 ++ (block207 ++ (block208 ++ (block209 ++ (block210 ++ (block211 ++ (block212 ++ (block213 ++ (block214 ++ block215)))))))))))))))))))))))
theorem group08_valid : ∀ r∈group08,r.valid := appendValid block192_valid (appendValid block193_valid (appendValid block194_valid (appendValid block195_valid (appendValid block196_valid (appendValid block197_valid (appendValid block198_valid (appendValid block199_valid (appendValid block200_valid (appendValid block201_valid (appendValid block202_valid (appendValid block203_valid (appendValid block204_valid (appendValid block205_valid (appendValid block206_valid (appendValid block207_valid (appendValid block208_valid (appendValid block209_valid (appendValid block210_valid (appendValid block211_valid (appendValid block212_valid (appendValid block213_valid (appendValid block214_valid (block215_valid)))))))))))))))))))))))



theorem seed216_valid : seed216.valid := by
  have h : seed216=block215.getLastD seed215 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed215_valid checked215_ordinary
theorem checked216_ordinary : PrefixTicket.check seed216 block216=true := PrefixTicket.fastVectorCheck_implies checked216
theorem block216_valid : ∀ r∈block216,r.valid := PrefixTicket.checked_valid seed216_valid checked216_ordinary

theorem seed217_valid : seed217.valid := by
  have h : seed217=block216.getLastD seed216 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed216_valid checked216_ordinary
theorem checked217_ordinary : PrefixTicket.check seed217 block217=true := PrefixTicket.fastVectorCheck_implies checked217
theorem block217_valid : ∀ r∈block217,r.valid := PrefixTicket.checked_valid seed217_valid checked217_ordinary

theorem seed218_valid : seed218.valid := by
  have h : seed218=block217.getLastD seed217 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed217_valid checked217_ordinary
theorem checked218_ordinary : PrefixTicket.check seed218 block218=true := PrefixTicket.fastVectorCheck_implies checked218
theorem block218_valid : ∀ r∈block218,r.valid := PrefixTicket.checked_valid seed218_valid checked218_ordinary

theorem seed219_valid : seed219.valid := by
  have h : seed219=block218.getLastD seed218 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed218_valid checked218_ordinary
theorem checked219_ordinary : PrefixTicket.check seed219 block219=true := PrefixTicket.fastVectorCheck_implies checked219
theorem block219_valid : ∀ r∈block219,r.valid := PrefixTicket.checked_valid seed219_valid checked219_ordinary

theorem seed220_valid : seed220.valid := by
  have h : seed220=block219.getLastD seed219 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed219_valid checked219_ordinary
theorem checked220_ordinary : PrefixTicket.check seed220 block220=true := PrefixTicket.fastVectorCheck_implies checked220
theorem block220_valid : ∀ r∈block220,r.valid := PrefixTicket.checked_valid seed220_valid checked220_ordinary

theorem seed221_valid : seed221.valid := by
  have h : seed221=block220.getLastD seed220 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed220_valid checked220_ordinary
theorem checked221_ordinary : PrefixTicket.check seed221 block221=true := PrefixTicket.fastVectorCheck_implies checked221
theorem block221_valid : ∀ r∈block221,r.valid := PrefixTicket.checked_valid seed221_valid checked221_ordinary

theorem seed222_valid : seed222.valid := by
  have h : seed222=block221.getLastD seed221 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed221_valid checked221_ordinary
theorem checked222_ordinary : PrefixTicket.check seed222 block222=true := PrefixTicket.fastVectorCheck_implies checked222
theorem block222_valid : ∀ r∈block222,r.valid := PrefixTicket.checked_valid seed222_valid checked222_ordinary

theorem seed223_valid : seed223.valid := by
  have h : seed223=block222.getLastD seed222 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed222_valid checked222_ordinary
theorem checked223_ordinary : PrefixTicket.check seed223 block223=true := PrefixTicket.fastVectorCheck_implies checked223
theorem block223_valid : ∀ r∈block223,r.valid := PrefixTicket.checked_valid seed223_valid checked223_ordinary

theorem seed224_valid : seed224.valid := by
  have h : seed224=block223.getLastD seed223 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed223_valid checked223_ordinary
theorem checked224_ordinary : PrefixTicket.check seed224 block224=true := PrefixTicket.fastVectorCheck_implies checked224
theorem block224_valid : ∀ r∈block224,r.valid := PrefixTicket.checked_valid seed224_valid checked224_ordinary

theorem seed225_valid : seed225.valid := by
  have h : seed225=block224.getLastD seed224 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed224_valid checked224_ordinary
theorem checked225_ordinary : PrefixTicket.check seed225 block225=true := PrefixTicket.fastVectorCheck_implies checked225
theorem block225_valid : ∀ r∈block225,r.valid := PrefixTicket.checked_valid seed225_valid checked225_ordinary

theorem seed226_valid : seed226.valid := by
  have h : seed226=block225.getLastD seed225 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed225_valid checked225_ordinary
theorem checked226_ordinary : PrefixTicket.check seed226 block226=true := PrefixTicket.fastVectorCheck_implies checked226
theorem block226_valid : ∀ r∈block226,r.valid := PrefixTicket.checked_valid seed226_valid checked226_ordinary

theorem seed227_valid : seed227.valid := by
  have h : seed227=block226.getLastD seed226 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed226_valid checked226_ordinary
theorem checked227_ordinary : PrefixTicket.check seed227 block227=true := PrefixTicket.fastVectorCheck_implies checked227
theorem block227_valid : ∀ r∈block227,r.valid := PrefixTicket.checked_valid seed227_valid checked227_ordinary

theorem seed228_valid : seed228.valid := by
  have h : seed228=block227.getLastD seed227 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed227_valid checked227_ordinary
theorem checked228_ordinary : PrefixTicket.check seed228 block228=true := PrefixTicket.fastVectorCheck_implies checked228
theorem block228_valid : ∀ r∈block228,r.valid := PrefixTicket.checked_valid seed228_valid checked228_ordinary

theorem seed229_valid : seed229.valid := by
  have h : seed229=block228.getLastD seed228 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed228_valid checked228_ordinary
theorem checked229_ordinary : PrefixTicket.check seed229 block229=true := PrefixTicket.fastVectorCheck_implies checked229
theorem block229_valid : ∀ r∈block229,r.valid := PrefixTicket.checked_valid seed229_valid checked229_ordinary

theorem seed230_valid : seed230.valid := by
  have h : seed230=block229.getLastD seed229 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed229_valid checked229_ordinary
theorem checked230_ordinary : PrefixTicket.check seed230 block230=true := PrefixTicket.fastVectorCheck_implies checked230
theorem block230_valid : ∀ r∈block230,r.valid := PrefixTicket.checked_valid seed230_valid checked230_ordinary

theorem seed231_valid : seed231.valid := by
  have h : seed231=block230.getLastD seed230 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed230_valid checked230_ordinary
theorem checked231_ordinary : PrefixTicket.check seed231 block231=true := PrefixTicket.fastVectorCheck_implies checked231
theorem block231_valid : ∀ r∈block231,r.valid := PrefixTicket.checked_valid seed231_valid checked231_ordinary

theorem seed232_valid : seed232.valid := by
  have h : seed232=block231.getLastD seed231 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed231_valid checked231_ordinary
theorem checked232_ordinary : PrefixTicket.check seed232 block232=true := PrefixTicket.fastVectorCheck_implies checked232
theorem block232_valid : ∀ r∈block232,r.valid := PrefixTicket.checked_valid seed232_valid checked232_ordinary

theorem seed233_valid : seed233.valid := by
  have h : seed233=block232.getLastD seed232 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed232_valid checked232_ordinary
theorem checked233_ordinary : PrefixTicket.check seed233 block233=true := PrefixTicket.fastVectorCheck_implies checked233
theorem block233_valid : ∀ r∈block233,r.valid := PrefixTicket.checked_valid seed233_valid checked233_ordinary

theorem seed234_valid : seed234.valid := by
  have h : seed234=block233.getLastD seed233 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed233_valid checked233_ordinary
theorem checked234_ordinary : PrefixTicket.check seed234 block234=true := PrefixTicket.fastVectorCheck_implies checked234
theorem block234_valid : ∀ r∈block234,r.valid := PrefixTicket.checked_valid seed234_valid checked234_ordinary

theorem seed235_valid : seed235.valid := by
  have h : seed235=block234.getLastD seed234 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed234_valid checked234_ordinary
theorem checked235_ordinary : PrefixTicket.check seed235 block235=true := PrefixTicket.fastVectorCheck_implies checked235
theorem block235_valid : ∀ r∈block235,r.valid := PrefixTicket.checked_valid seed235_valid checked235_ordinary

theorem seed236_valid : seed236.valid := by
  have h : seed236=block235.getLastD seed235 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed235_valid checked235_ordinary
theorem checked236_ordinary : PrefixTicket.check seed236 block236=true := PrefixTicket.fastVectorCheck_implies checked236
theorem block236_valid : ∀ r∈block236,r.valid := PrefixTicket.checked_valid seed236_valid checked236_ordinary

theorem seed237_valid : seed237.valid := by
  have h : seed237=block236.getLastD seed236 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed236_valid checked236_ordinary
theorem checked237_ordinary : PrefixTicket.check seed237 block237=true := PrefixTicket.fastVectorCheck_implies checked237
theorem block237_valid : ∀ r∈block237,r.valid := PrefixTicket.checked_valid seed237_valid checked237_ordinary

theorem seed238_valid : seed238.valid := by
  have h : seed238=block237.getLastD seed237 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed237_valid checked237_ordinary
theorem checked238_ordinary : PrefixTicket.check seed238 block238=true := PrefixTicket.fastVectorCheck_implies checked238
theorem block238_valid : ∀ r∈block238,r.valid := PrefixTicket.checked_valid seed238_valid checked238_ordinary

theorem seed239_valid : seed239.valid := by
  have h : seed239=block238.getLastD seed238 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed238_valid checked238_ordinary
theorem checked239_ordinary : PrefixTicket.check seed239 block239=true := PrefixTicket.fastVectorCheck_implies checked239
theorem block239_valid : ∀ r∈block239,r.valid := PrefixTicket.checked_valid seed239_valid checked239_ordinary

def group09 : List PrefixTicket := (block216 ++ (block217 ++ (block218 ++ (block219 ++ (block220 ++ (block221 ++ (block222 ++ (block223 ++ (block224 ++ (block225 ++ (block226 ++ (block227 ++ (block228 ++ (block229 ++ (block230 ++ (block231 ++ (block232 ++ (block233 ++ (block234 ++ (block235 ++ (block236 ++ (block237 ++ (block238 ++ block239)))))))))))))))))))))))
theorem group09_valid : ∀ r∈group09,r.valid := appendValid block216_valid (appendValid block217_valid (appendValid block218_valid (appendValid block219_valid (appendValid block220_valid (appendValid block221_valid (appendValid block222_valid (appendValid block223_valid (appendValid block224_valid (appendValid block225_valid (appendValid block226_valid (appendValid block227_valid (appendValid block228_valid (appendValid block229_valid (appendValid block230_valid (appendValid block231_valid (appendValid block232_valid (appendValid block233_valid (appendValid block234_valid (appendValid block235_valid (appendValid block236_valid (appendValid block237_valid (appendValid block238_valid (block239_valid)))))))))))))))))))))))



theorem seed240_valid : seed240.valid := by
  have h : seed240=block239.getLastD seed239 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed239_valid checked239_ordinary
theorem checked240_ordinary : PrefixTicket.check seed240 block240=true := PrefixTicket.fastVectorCheck_implies checked240
theorem block240_valid : ∀ r∈block240,r.valid := PrefixTicket.checked_valid seed240_valid checked240_ordinary

theorem seed241_valid : seed241.valid := by
  have h : seed241=block240.getLastD seed240 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed240_valid checked240_ordinary
theorem checked241_ordinary : PrefixTicket.check seed241 block241=true := PrefixTicket.fastVectorCheck_implies checked241
theorem block241_valid : ∀ r∈block241,r.valid := PrefixTicket.checked_valid seed241_valid checked241_ordinary

theorem seed242_valid : seed242.valid := by
  have h : seed242=block241.getLastD seed241 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed241_valid checked241_ordinary
theorem checked242_ordinary : PrefixTicket.check seed242 block242=true := PrefixTicket.fastVectorCheck_implies checked242
theorem block242_valid : ∀ r∈block242,r.valid := PrefixTicket.checked_valid seed242_valid checked242_ordinary

theorem seed243_valid : seed243.valid := by
  have h : seed243=block242.getLastD seed242 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed242_valid checked242_ordinary
theorem checked243_ordinary : PrefixTicket.check seed243 block243=true := PrefixTicket.fastVectorCheck_implies checked243
theorem block243_valid : ∀ r∈block243,r.valid := PrefixTicket.checked_valid seed243_valid checked243_ordinary

theorem seed244_valid : seed244.valid := by
  have h : seed244=block243.getLastD seed243 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed243_valid checked243_ordinary
theorem checked244_ordinary : PrefixTicket.check seed244 block244=true := PrefixTicket.fastVectorCheck_implies checked244
theorem block244_valid : ∀ r∈block244,r.valid := PrefixTicket.checked_valid seed244_valid checked244_ordinary

theorem seed245_valid : seed245.valid := by
  have h : seed245=block244.getLastD seed244 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed244_valid checked244_ordinary
theorem checked245_ordinary : PrefixTicket.check seed245 block245=true := PrefixTicket.fastVectorCheck_implies checked245
theorem block245_valid : ∀ r∈block245,r.valid := PrefixTicket.checked_valid seed245_valid checked245_ordinary

theorem seed246_valid : seed246.valid := by
  have h : seed246=block245.getLastD seed245 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed245_valid checked245_ordinary
theorem checked246_ordinary : PrefixTicket.check seed246 block246=true := PrefixTicket.fastVectorCheck_implies checked246
theorem block246_valid : ∀ r∈block246,r.valid := PrefixTicket.checked_valid seed246_valid checked246_ordinary

theorem seed247_valid : seed247.valid := by
  have h : seed247=block246.getLastD seed246 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed246_valid checked246_ordinary
theorem checked247_ordinary : PrefixTicket.check seed247 block247=true := PrefixTicket.fastVectorCheck_implies checked247
theorem block247_valid : ∀ r∈block247,r.valid := PrefixTicket.checked_valid seed247_valid checked247_ordinary

theorem seed248_valid : seed248.valid := by
  have h : seed248=block247.getLastD seed247 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed247_valid checked247_ordinary
theorem checked248_ordinary : PrefixTicket.check seed248 block248=true := PrefixTicket.fastVectorCheck_implies checked248
theorem block248_valid : ∀ r∈block248,r.valid := PrefixTicket.checked_valid seed248_valid checked248_ordinary

theorem seed249_valid : seed249.valid := by
  have h : seed249=block248.getLastD seed248 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed248_valid checked248_ordinary
theorem checked249_ordinary : PrefixTicket.check seed249 block249=true := PrefixTicket.fastVectorCheck_implies checked249
theorem block249_valid : ∀ r∈block249,r.valid := PrefixTicket.checked_valid seed249_valid checked249_ordinary

theorem seed250_valid : seed250.valid := by
  have h : seed250=block249.getLastD seed249 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed249_valid checked249_ordinary
theorem checked250_ordinary : PrefixTicket.check seed250 block250=true := PrefixTicket.fastVectorCheck_implies checked250
theorem block250_valid : ∀ r∈block250,r.valid := PrefixTicket.checked_valid seed250_valid checked250_ordinary

theorem seed251_valid : seed251.valid := by
  have h : seed251=block250.getLastD seed250 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed250_valid checked250_ordinary
theorem checked251_ordinary : PrefixTicket.check seed251 block251=true := PrefixTicket.fastVectorCheck_implies checked251
theorem block251_valid : ∀ r∈block251,r.valid := PrefixTicket.checked_valid seed251_valid checked251_ordinary

theorem seed252_valid : seed252.valid := by
  have h : seed252=block251.getLastD seed251 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed251_valid checked251_ordinary
theorem checked252_ordinary : PrefixTicket.check seed252 block252=true := PrefixTicket.fastVectorCheck_implies checked252
theorem block252_valid : ∀ r∈block252,r.valid := PrefixTicket.checked_valid seed252_valid checked252_ordinary

theorem seed253_valid : seed253.valid := by
  have h : seed253=block252.getLastD seed252 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed252_valid checked252_ordinary
theorem checked253_ordinary : PrefixTicket.check seed253 block253=true := PrefixTicket.fastVectorCheck_implies checked253
theorem block253_valid : ∀ r∈block253,r.valid := PrefixTicket.checked_valid seed253_valid checked253_ordinary

theorem seed254_valid : seed254.valid := by
  have h : seed254=block253.getLastD seed253 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed253_valid checked253_ordinary
theorem checked254_ordinary : PrefixTicket.check seed254 block254=true := PrefixTicket.fastVectorCheck_implies checked254
theorem block254_valid : ∀ r∈block254,r.valid := PrefixTicket.checked_valid seed254_valid checked254_ordinary

theorem seed255_valid : seed255.valid := by
  have h : seed255=block254.getLastD seed254 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed254_valid checked254_ordinary
theorem checked255_ordinary : PrefixTicket.check seed255 block255=true := PrefixTicket.fastVectorCheck_implies checked255
theorem block255_valid : ∀ r∈block255,r.valid := PrefixTicket.checked_valid seed255_valid checked255_ordinary

theorem seed256_valid : seed256.valid := by
  have h : seed256=block255.getLastD seed255 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed255_valid checked255_ordinary
theorem checked256_ordinary : PrefixTicket.check seed256 block256=true := PrefixTicket.fastVectorCheck_implies checked256
theorem block256_valid : ∀ r∈block256,r.valid := PrefixTicket.checked_valid seed256_valid checked256_ordinary

theorem seed257_valid : seed257.valid := by
  have h : seed257=block256.getLastD seed256 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed256_valid checked256_ordinary
theorem checked257_ordinary : PrefixTicket.check seed257 block257=true := PrefixTicket.fastVectorCheck_implies checked257
theorem block257_valid : ∀ r∈block257,r.valid := PrefixTicket.checked_valid seed257_valid checked257_ordinary

theorem seed258_valid : seed258.valid := by
  have h : seed258=block257.getLastD seed257 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed257_valid checked257_ordinary
theorem checked258_ordinary : PrefixTicket.check seed258 block258=true := PrefixTicket.fastVectorCheck_implies checked258
theorem block258_valid : ∀ r∈block258,r.valid := PrefixTicket.checked_valid seed258_valid checked258_ordinary

theorem seed259_valid : seed259.valid := by
  have h : seed259=block258.getLastD seed258 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed258_valid checked258_ordinary
theorem checked259_ordinary : PrefixTicket.check seed259 block259=true := PrefixTicket.fastVectorCheck_implies checked259
theorem block259_valid : ∀ r∈block259,r.valid := PrefixTicket.checked_valid seed259_valid checked259_ordinary

theorem seed260_valid : seed260.valid := by
  have h : seed260=block259.getLastD seed259 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed259_valid checked259_ordinary
theorem checked260_ordinary : PrefixTicket.check seed260 block260=true := PrefixTicket.fastVectorCheck_implies checked260
theorem block260_valid : ∀ r∈block260,r.valid := PrefixTicket.checked_valid seed260_valid checked260_ordinary

theorem seed261_valid : seed261.valid := by
  have h : seed261=block260.getLastD seed260 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed260_valid checked260_ordinary
theorem checked261_ordinary : PrefixTicket.check seed261 block261=true := PrefixTicket.fastVectorCheck_implies checked261
theorem block261_valid : ∀ r∈block261,r.valid := PrefixTicket.checked_valid seed261_valid checked261_ordinary

theorem seed262_valid : seed262.valid := by
  have h : seed262=block261.getLastD seed261 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed261_valid checked261_ordinary
theorem checked262_ordinary : PrefixTicket.check seed262 block262=true := PrefixTicket.fastVectorCheck_implies checked262
theorem block262_valid : ∀ r∈block262,r.valid := PrefixTicket.checked_valid seed262_valid checked262_ordinary

theorem seed263_valid : seed263.valid := by
  have h : seed263=block262.getLastD seed262 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed262_valid checked262_ordinary
theorem checked263_ordinary : PrefixTicket.check seed263 block263=true := PrefixTicket.fastVectorCheck_implies checked263
theorem block263_valid : ∀ r∈block263,r.valid := PrefixTicket.checked_valid seed263_valid checked263_ordinary

def group10 : List PrefixTicket := (block240 ++ (block241 ++ (block242 ++ (block243 ++ (block244 ++ (block245 ++ (block246 ++ (block247 ++ (block248 ++ (block249 ++ (block250 ++ (block251 ++ (block252 ++ (block253 ++ (block254 ++ (block255 ++ (block256 ++ (block257 ++ (block258 ++ (block259 ++ (block260 ++ (block261 ++ (block262 ++ block263)))))))))))))))))))))))
theorem group10_valid : ∀ r∈group10,r.valid := appendValid block240_valid (appendValid block241_valid (appendValid block242_valid (appendValid block243_valid (appendValid block244_valid (appendValid block245_valid (appendValid block246_valid (appendValid block247_valid (appendValid block248_valid (appendValid block249_valid (appendValid block250_valid (appendValid block251_valid (appendValid block252_valid (appendValid block253_valid (appendValid block254_valid (appendValid block255_valid (appendValid block256_valid (appendValid block257_valid (appendValid block258_valid (appendValid block259_valid (appendValid block260_valid (appendValid block261_valid (appendValid block262_valid (block263_valid)))))))))))))))))))))))



theorem seed264_valid : seed264.valid := by
  have h : seed264=block263.getLastD seed263 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed263_valid checked263_ordinary
theorem checked264_ordinary : PrefixTicket.check seed264 block264=true := PrefixTicket.fastVectorCheck_implies checked264
theorem block264_valid : ∀ r∈block264,r.valid := PrefixTicket.checked_valid seed264_valid checked264_ordinary

theorem seed265_valid : seed265.valid := by
  have h : seed265=block264.getLastD seed264 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed264_valid checked264_ordinary
theorem checked265_ordinary : PrefixTicket.check seed265 block265=true := PrefixTicket.fastVectorCheck_implies checked265
theorem block265_valid : ∀ r∈block265,r.valid := PrefixTicket.checked_valid seed265_valid checked265_ordinary

theorem seed266_valid : seed266.valid := by
  have h : seed266=block265.getLastD seed265 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed265_valid checked265_ordinary
theorem checked266_ordinary : PrefixTicket.check seed266 block266=true := PrefixTicket.fastVectorCheck_implies checked266
theorem block266_valid : ∀ r∈block266,r.valid := PrefixTicket.checked_valid seed266_valid checked266_ordinary

theorem seed267_valid : seed267.valid := by
  have h : seed267=block266.getLastD seed266 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed266_valid checked266_ordinary
theorem checked267_ordinary : PrefixTicket.check seed267 block267=true := PrefixTicket.fastVectorCheck_implies checked267
theorem block267_valid : ∀ r∈block267,r.valid := PrefixTicket.checked_valid seed267_valid checked267_ordinary

theorem seed268_valid : seed268.valid := by
  have h : seed268=block267.getLastD seed267 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed267_valid checked267_ordinary
theorem checked268_ordinary : PrefixTicket.check seed268 block268=true := PrefixTicket.fastVectorCheck_implies checked268
theorem block268_valid : ∀ r∈block268,r.valid := PrefixTicket.checked_valid seed268_valid checked268_ordinary

theorem seed269_valid : seed269.valid := by
  have h : seed269=block268.getLastD seed268 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed268_valid checked268_ordinary
theorem checked269_ordinary : PrefixTicket.check seed269 block269=true := PrefixTicket.fastVectorCheck_implies checked269
theorem block269_valid : ∀ r∈block269,r.valid := PrefixTicket.checked_valid seed269_valid checked269_ordinary

theorem seed270_valid : seed270.valid := by
  have h : seed270=block269.getLastD seed269 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed269_valid checked269_ordinary
theorem checked270_ordinary : PrefixTicket.check seed270 block270=true := PrefixTicket.fastVectorCheck_implies checked270
theorem block270_valid : ∀ r∈block270,r.valid := PrefixTicket.checked_valid seed270_valid checked270_ordinary

theorem seed271_valid : seed271.valid := by
  have h : seed271=block270.getLastD seed270 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed270_valid checked270_ordinary
theorem checked271_ordinary : PrefixTicket.check seed271 block271=true := PrefixTicket.fastVectorCheck_implies checked271
theorem block271_valid : ∀ r∈block271,r.valid := PrefixTicket.checked_valid seed271_valid checked271_ordinary

theorem seed272_valid : seed272.valid := by
  have h : seed272=block271.getLastD seed271 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed271_valid checked271_ordinary
theorem checked272_ordinary : PrefixTicket.check seed272 block272=true := PrefixTicket.fastVectorCheck_implies checked272
theorem block272_valid : ∀ r∈block272,r.valid := PrefixTicket.checked_valid seed272_valid checked272_ordinary

theorem seed273_valid : seed273.valid := by
  have h : seed273=block272.getLastD seed272 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed272_valid checked272_ordinary
theorem checked273_ordinary : PrefixTicket.check seed273 block273=true := PrefixTicket.fastVectorCheck_implies checked273
theorem block273_valid : ∀ r∈block273,r.valid := PrefixTicket.checked_valid seed273_valid checked273_ordinary

theorem seed274_valid : seed274.valid := by
  have h : seed274=block273.getLastD seed273 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed273_valid checked273_ordinary
theorem checked274_ordinary : PrefixTicket.check seed274 block274=true := PrefixTicket.fastVectorCheck_implies checked274
theorem block274_valid : ∀ r∈block274,r.valid := PrefixTicket.checked_valid seed274_valid checked274_ordinary

theorem seed275_valid : seed275.valid := by
  have h : seed275=block274.getLastD seed274 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed274_valid checked274_ordinary
theorem checked275_ordinary : PrefixTicket.check seed275 block275=true := PrefixTicket.fastVectorCheck_implies checked275
theorem block275_valid : ∀ r∈block275,r.valid := PrefixTicket.checked_valid seed275_valid checked275_ordinary

theorem seed276_valid : seed276.valid := by
  have h : seed276=block275.getLastD seed275 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed275_valid checked275_ordinary
theorem checked276_ordinary : PrefixTicket.check seed276 block276=true := PrefixTicket.fastVectorCheck_implies checked276
theorem block276_valid : ∀ r∈block276,r.valid := PrefixTicket.checked_valid seed276_valid checked276_ordinary

theorem seed277_valid : seed277.valid := by
  have h : seed277=block276.getLastD seed276 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed276_valid checked276_ordinary
theorem checked277_ordinary : PrefixTicket.check seed277 block277=true := PrefixTicket.fastVectorCheck_implies checked277
theorem block277_valid : ∀ r∈block277,r.valid := PrefixTicket.checked_valid seed277_valid checked277_ordinary

theorem seed278_valid : seed278.valid := by
  have h : seed278=block277.getLastD seed277 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed277_valid checked277_ordinary
theorem checked278_ordinary : PrefixTicket.check seed278 block278=true := PrefixTicket.fastVectorCheck_implies checked278
theorem block278_valid : ∀ r∈block278,r.valid := PrefixTicket.checked_valid seed278_valid checked278_ordinary

theorem seed279_valid : seed279.valid := by
  have h : seed279=block278.getLastD seed278 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed278_valid checked278_ordinary
theorem checked279_ordinary : PrefixTicket.check seed279 block279=true := PrefixTicket.fastVectorCheck_implies checked279
theorem block279_valid : ∀ r∈block279,r.valid := PrefixTicket.checked_valid seed279_valid checked279_ordinary

theorem seed280_valid : seed280.valid := by
  have h : seed280=block279.getLastD seed279 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed279_valid checked279_ordinary
theorem checked280_ordinary : PrefixTicket.check seed280 block280=true := PrefixTicket.fastVectorCheck_implies checked280
theorem block280_valid : ∀ r∈block280,r.valid := PrefixTicket.checked_valid seed280_valid checked280_ordinary

theorem seed281_valid : seed281.valid := by
  have h : seed281=block280.getLastD seed280 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed280_valid checked280_ordinary
theorem checked281_ordinary : PrefixTicket.check seed281 block281=true := PrefixTicket.fastVectorCheck_implies checked281
theorem block281_valid : ∀ r∈block281,r.valid := PrefixTicket.checked_valid seed281_valid checked281_ordinary

theorem seed282_valid : seed282.valid := by
  have h : seed282=block281.getLastD seed281 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed281_valid checked281_ordinary
theorem checked282_ordinary : PrefixTicket.check seed282 block282=true := PrefixTicket.fastVectorCheck_implies checked282
theorem block282_valid : ∀ r∈block282,r.valid := PrefixTicket.checked_valid seed282_valid checked282_ordinary

theorem seed283_valid : seed283.valid := by
  have h : seed283=block282.getLastD seed282 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed282_valid checked282_ordinary
theorem checked283_ordinary : PrefixTicket.check seed283 block283=true := PrefixTicket.fastVectorCheck_implies checked283
theorem block283_valid : ∀ r∈block283,r.valid := PrefixTicket.checked_valid seed283_valid checked283_ordinary

theorem seed284_valid : seed284.valid := by
  have h : seed284=block283.getLastD seed283 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed283_valid checked283_ordinary
theorem checked284_ordinary : PrefixTicket.check seed284 block284=true := PrefixTicket.fastVectorCheck_implies checked284
theorem block284_valid : ∀ r∈block284,r.valid := PrefixTicket.checked_valid seed284_valid checked284_ordinary

theorem seed285_valid : seed285.valid := by
  have h : seed285=block284.getLastD seed284 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed284_valid checked284_ordinary
theorem checked285_ordinary : PrefixTicket.check seed285 block285=true := PrefixTicket.fastVectorCheck_implies checked285
theorem block285_valid : ∀ r∈block285,r.valid := PrefixTicket.checked_valid seed285_valid checked285_ordinary

theorem seed286_valid : seed286.valid := by
  have h : seed286=block285.getLastD seed285 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed285_valid checked285_ordinary
theorem checked286_ordinary : PrefixTicket.check seed286 block286=true := PrefixTicket.fastVectorCheck_implies checked286
theorem block286_valid : ∀ r∈block286,r.valid := PrefixTicket.checked_valid seed286_valid checked286_ordinary

theorem seed287_valid : seed287.valid := by
  have h : seed287=block286.getLastD seed286 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed286_valid checked286_ordinary
theorem checked287_ordinary : PrefixTicket.check seed287 block287=true := PrefixTicket.fastVectorCheck_implies checked287
theorem block287_valid : ∀ r∈block287,r.valid := PrefixTicket.checked_valid seed287_valid checked287_ordinary

def group11 : List PrefixTicket := (block264 ++ (block265 ++ (block266 ++ (block267 ++ (block268 ++ (block269 ++ (block270 ++ (block271 ++ (block272 ++ (block273 ++ (block274 ++ (block275 ++ (block276 ++ (block277 ++ (block278 ++ (block279 ++ (block280 ++ (block281 ++ (block282 ++ (block283 ++ (block284 ++ (block285 ++ (block286 ++ block287)))))))))))))))))))))))
theorem group11_valid : ∀ r∈group11,r.valid := appendValid block264_valid (appendValid block265_valid (appendValid block266_valid (appendValid block267_valid (appendValid block268_valid (appendValid block269_valid (appendValid block270_valid (appendValid block271_valid (appendValid block272_valid (appendValid block273_valid (appendValid block274_valid (appendValid block275_valid (appendValid block276_valid (appendValid block277_valid (appendValid block278_valid (appendValid block279_valid (appendValid block280_valid (appendValid block281_valid (appendValid block282_valid (appendValid block283_valid (appendValid block284_valid (appendValid block285_valid (appendValid block286_valid (block287_valid)))))))))))))))))))))))



theorem seed288_valid : seed288.valid := by
  have h : seed288=block287.getLastD seed287 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed287_valid checked287_ordinary
theorem checked288_ordinary : PrefixTicket.check seed288 block288=true := PrefixTicket.fastVectorCheck_implies checked288
theorem block288_valid : ∀ r∈block288,r.valid := PrefixTicket.checked_valid seed288_valid checked288_ordinary

theorem seed289_valid : seed289.valid := by
  have h : seed289=block288.getLastD seed288 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed288_valid checked288_ordinary
theorem checked289_ordinary : PrefixTicket.check seed289 block289=true := PrefixTicket.fastVectorCheck_implies checked289
theorem block289_valid : ∀ r∈block289,r.valid := PrefixTicket.checked_valid seed289_valid checked289_ordinary

theorem seed290_valid : seed290.valid := by
  have h : seed290=block289.getLastD seed289 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed289_valid checked289_ordinary
theorem checked290_ordinary : PrefixTicket.check seed290 block290=true := PrefixTicket.fastVectorCheck_implies checked290
theorem block290_valid : ∀ r∈block290,r.valid := PrefixTicket.checked_valid seed290_valid checked290_ordinary

theorem seed291_valid : seed291.valid := by
  have h : seed291=block290.getLastD seed290 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed290_valid checked290_ordinary
theorem checked291_ordinary : PrefixTicket.check seed291 block291=true := PrefixTicket.fastVectorCheck_implies checked291
theorem block291_valid : ∀ r∈block291,r.valid := PrefixTicket.checked_valid seed291_valid checked291_ordinary

theorem seed292_valid : seed292.valid := by
  have h : seed292=block291.getLastD seed291 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed291_valid checked291_ordinary
theorem checked292_ordinary : PrefixTicket.check seed292 block292=true := PrefixTicket.fastVectorCheck_implies checked292
theorem block292_valid : ∀ r∈block292,r.valid := PrefixTicket.checked_valid seed292_valid checked292_ordinary

theorem seed293_valid : seed293.valid := by
  have h : seed293=block292.getLastD seed292 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed292_valid checked292_ordinary
theorem checked293_ordinary : PrefixTicket.check seed293 block293=true := PrefixTicket.fastVectorCheck_implies checked293
theorem block293_valid : ∀ r∈block293,r.valid := PrefixTicket.checked_valid seed293_valid checked293_ordinary

theorem seed294_valid : seed294.valid := by
  have h : seed294=block293.getLastD seed293 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed293_valid checked293_ordinary
theorem checked294_ordinary : PrefixTicket.check seed294 block294=true := PrefixTicket.fastVectorCheck_implies checked294
theorem block294_valid : ∀ r∈block294,r.valid := PrefixTicket.checked_valid seed294_valid checked294_ordinary

theorem seed295_valid : seed295.valid := by
  have h : seed295=block294.getLastD seed294 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed294_valid checked294_ordinary
theorem checked295_ordinary : PrefixTicket.check seed295 block295=true := PrefixTicket.fastVectorCheck_implies checked295
theorem block295_valid : ∀ r∈block295,r.valid := PrefixTicket.checked_valid seed295_valid checked295_ordinary

theorem seed296_valid : seed296.valid := by
  have h : seed296=block295.getLastD seed295 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed295_valid checked295_ordinary
theorem checked296_ordinary : PrefixTicket.check seed296 block296=true := PrefixTicket.fastVectorCheck_implies checked296
theorem block296_valid : ∀ r∈block296,r.valid := PrefixTicket.checked_valid seed296_valid checked296_ordinary

theorem seed297_valid : seed297.valid := by
  have h : seed297=block296.getLastD seed296 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed296_valid checked296_ordinary
theorem checked297_ordinary : PrefixTicket.check seed297 block297=true := PrefixTicket.fastVectorCheck_implies checked297
theorem block297_valid : ∀ r∈block297,r.valid := PrefixTicket.checked_valid seed297_valid checked297_ordinary

theorem seed298_valid : seed298.valid := by
  have h : seed298=block297.getLastD seed297 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed297_valid checked297_ordinary
theorem checked298_ordinary : PrefixTicket.check seed298 block298=true := PrefixTicket.fastVectorCheck_implies checked298
theorem block298_valid : ∀ r∈block298,r.valid := PrefixTicket.checked_valid seed298_valid checked298_ordinary

theorem seed299_valid : seed299.valid := by
  have h : seed299=block298.getLastD seed298 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed298_valid checked298_ordinary
theorem checked299_ordinary : PrefixTicket.check seed299 block299=true := PrefixTicket.fastVectorCheck_implies checked299
theorem block299_valid : ∀ r∈block299,r.valid := PrefixTicket.checked_valid seed299_valid checked299_ordinary

theorem seed300_valid : seed300.valid := by
  have h : seed300=block299.getLastD seed299 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed299_valid checked299_ordinary
theorem checked300_ordinary : PrefixTicket.check seed300 block300=true := PrefixTicket.fastVectorCheck_implies checked300
theorem block300_valid : ∀ r∈block300,r.valid := PrefixTicket.checked_valid seed300_valid checked300_ordinary

theorem seed301_valid : seed301.valid := by
  have h : seed301=block300.getLastD seed300 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed300_valid checked300_ordinary
theorem checked301_ordinary : PrefixTicket.check seed301 block301=true := PrefixTicket.fastVectorCheck_implies checked301
theorem block301_valid : ∀ r∈block301,r.valid := PrefixTicket.checked_valid seed301_valid checked301_ordinary

theorem seed302_valid : seed302.valid := by
  have h : seed302=block301.getLastD seed301 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed301_valid checked301_ordinary
theorem checked302_ordinary : PrefixTicket.check seed302 block302=true := PrefixTicket.fastVectorCheck_implies checked302
theorem block302_valid : ∀ r∈block302,r.valid := PrefixTicket.checked_valid seed302_valid checked302_ordinary

theorem seed303_valid : seed303.valid := by
  have h : seed303=block302.getLastD seed302 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed302_valid checked302_ordinary
theorem checked303_ordinary : PrefixTicket.check seed303 block303=true := PrefixTicket.fastVectorCheck_implies checked303
theorem block303_valid : ∀ r∈block303,r.valid := PrefixTicket.checked_valid seed303_valid checked303_ordinary

theorem seed304_valid : seed304.valid := by
  have h : seed304=block303.getLastD seed303 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed303_valid checked303_ordinary
theorem checked304_ordinary : PrefixTicket.check seed304 block304=true := PrefixTicket.fastVectorCheck_implies checked304
theorem block304_valid : ∀ r∈block304,r.valid := PrefixTicket.checked_valid seed304_valid checked304_ordinary

theorem seed305_valid : seed305.valid := by
  have h : seed305=block304.getLastD seed304 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed304_valid checked304_ordinary
theorem checked305_ordinary : PrefixTicket.check seed305 block305=true := PrefixTicket.fastVectorCheck_implies checked305
theorem block305_valid : ∀ r∈block305,r.valid := PrefixTicket.checked_valid seed305_valid checked305_ordinary

theorem seed306_valid : seed306.valid := by
  have h : seed306=block305.getLastD seed305 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed305_valid checked305_ordinary
theorem checked306_ordinary : PrefixTicket.check seed306 block306=true := PrefixTicket.fastVectorCheck_implies checked306
theorem block306_valid : ∀ r∈block306,r.valid := PrefixTicket.checked_valid seed306_valid checked306_ordinary

theorem seed307_valid : seed307.valid := by
  have h : seed307=block306.getLastD seed306 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed306_valid checked306_ordinary
theorem checked307_ordinary : PrefixTicket.check seed307 block307=true := PrefixTicket.fastVectorCheck_implies checked307
theorem block307_valid : ∀ r∈block307,r.valid := PrefixTicket.checked_valid seed307_valid checked307_ordinary

theorem seed308_valid : seed308.valid := by
  have h : seed308=block307.getLastD seed307 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed307_valid checked307_ordinary
theorem checked308_ordinary : PrefixTicket.check seed308 block308=true := PrefixTicket.fastVectorCheck_implies checked308
theorem block308_valid : ∀ r∈block308,r.valid := PrefixTicket.checked_valid seed308_valid checked308_ordinary

theorem seed309_valid : seed309.valid := by
  have h : seed309=block308.getLastD seed308 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed308_valid checked308_ordinary
theorem checked309_ordinary : PrefixTicket.check seed309 block309=true := PrefixTicket.fastVectorCheck_implies checked309
theorem block309_valid : ∀ r∈block309,r.valid := PrefixTicket.checked_valid seed309_valid checked309_ordinary

theorem seed310_valid : seed310.valid := by
  have h : seed310=block309.getLastD seed309 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed309_valid checked309_ordinary
theorem checked310_ordinary : PrefixTicket.check seed310 block310=true := PrefixTicket.fastVectorCheck_implies checked310
theorem block310_valid : ∀ r∈block310,r.valid := PrefixTicket.checked_valid seed310_valid checked310_ordinary

theorem seed311_valid : seed311.valid := by
  have h : seed311=block310.getLastD seed310 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed310_valid checked310_ordinary
theorem checked311_ordinary : PrefixTicket.check seed311 block311=true := PrefixTicket.fastVectorCheck_implies checked311
theorem block311_valid : ∀ r∈block311,r.valid := PrefixTicket.checked_valid seed311_valid checked311_ordinary

def group12 : List PrefixTicket := (block288 ++ (block289 ++ (block290 ++ (block291 ++ (block292 ++ (block293 ++ (block294 ++ (block295 ++ (block296 ++ (block297 ++ (block298 ++ (block299 ++ (block300 ++ (block301 ++ (block302 ++ (block303 ++ (block304 ++ (block305 ++ (block306 ++ (block307 ++ (block308 ++ (block309 ++ (block310 ++ block311)))))))))))))))))))))))
theorem group12_valid : ∀ r∈group12,r.valid := appendValid block288_valid (appendValid block289_valid (appendValid block290_valid (appendValid block291_valid (appendValid block292_valid (appendValid block293_valid (appendValid block294_valid (appendValid block295_valid (appendValid block296_valid (appendValid block297_valid (appendValid block298_valid (appendValid block299_valid (appendValid block300_valid (appendValid block301_valid (appendValid block302_valid (appendValid block303_valid (appendValid block304_valid (appendValid block305_valid (appendValid block306_valid (appendValid block307_valid (appendValid block308_valid (appendValid block309_valid (appendValid block310_valid (block311_valid)))))))))))))))))))))))



theorem seed312_valid : seed312.valid := by
  have h : seed312=block311.getLastD seed311 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed311_valid checked311_ordinary
theorem checked312_ordinary : PrefixTicket.check seed312 block312=true := PrefixTicket.fastVectorCheck_implies checked312
theorem block312_valid : ∀ r∈block312,r.valid := PrefixTicket.checked_valid seed312_valid checked312_ordinary

theorem seed313_valid : seed313.valid := by
  have h : seed313=block312.getLastD seed312 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed312_valid checked312_ordinary
theorem checked313_ordinary : PrefixTicket.check seed313 block313=true := PrefixTicket.fastVectorCheck_implies checked313
theorem block313_valid : ∀ r∈block313,r.valid := PrefixTicket.checked_valid seed313_valid checked313_ordinary

theorem seed314_valid : seed314.valid := by
  have h : seed314=block313.getLastD seed313 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed313_valid checked313_ordinary
theorem checked314_ordinary : PrefixTicket.check seed314 block314=true := PrefixTicket.fastVectorCheck_implies checked314
theorem block314_valid : ∀ r∈block314,r.valid := PrefixTicket.checked_valid seed314_valid checked314_ordinary

theorem seed315_valid : seed315.valid := by
  have h : seed315=block314.getLastD seed314 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed314_valid checked314_ordinary
theorem checked315_ordinary : PrefixTicket.check seed315 block315=true := PrefixTicket.fastVectorCheck_implies checked315
theorem block315_valid : ∀ r∈block315,r.valid := PrefixTicket.checked_valid seed315_valid checked315_ordinary

theorem seed316_valid : seed316.valid := by
  have h : seed316=block315.getLastD seed315 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed315_valid checked315_ordinary
theorem checked316_ordinary : PrefixTicket.check seed316 block316=true := PrefixTicket.fastVectorCheck_implies checked316
theorem block316_valid : ∀ r∈block316,r.valid := PrefixTicket.checked_valid seed316_valid checked316_ordinary

theorem seed317_valid : seed317.valid := by
  have h : seed317=block316.getLastD seed316 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed316_valid checked316_ordinary
theorem checked317_ordinary : PrefixTicket.check seed317 block317=true := PrefixTicket.fastVectorCheck_implies checked317
theorem block317_valid : ∀ r∈block317,r.valid := PrefixTicket.checked_valid seed317_valid checked317_ordinary

theorem seed318_valid : seed318.valid := by
  have h : seed318=block317.getLastD seed317 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed317_valid checked317_ordinary
theorem checked318_ordinary : PrefixTicket.check seed318 block318=true := PrefixTicket.fastVectorCheck_implies checked318
theorem block318_valid : ∀ r∈block318,r.valid := PrefixTicket.checked_valid seed318_valid checked318_ordinary

theorem seed319_valid : seed319.valid := by
  have h : seed319=block318.getLastD seed318 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed318_valid checked318_ordinary
theorem checked319_ordinary : PrefixTicket.check seed319 block319=true := PrefixTicket.fastVectorCheck_implies checked319
theorem block319_valid : ∀ r∈block319,r.valid := PrefixTicket.checked_valid seed319_valid checked319_ordinary

theorem seed320_valid : seed320.valid := by
  have h : seed320=block319.getLastD seed319 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed319_valid checked319_ordinary
theorem checked320_ordinary : PrefixTicket.check seed320 block320=true := PrefixTicket.fastVectorCheck_implies checked320
theorem block320_valid : ∀ r∈block320,r.valid := PrefixTicket.checked_valid seed320_valid checked320_ordinary

theorem seed321_valid : seed321.valid := by
  have h : seed321=block320.getLastD seed320 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed320_valid checked320_ordinary
theorem checked321_ordinary : PrefixTicket.check seed321 block321=true := PrefixTicket.fastVectorCheck_implies checked321
theorem block321_valid : ∀ r∈block321,r.valid := PrefixTicket.checked_valid seed321_valid checked321_ordinary

theorem seed322_valid : seed322.valid := by
  have h : seed322=block321.getLastD seed321 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed321_valid checked321_ordinary
theorem checked322_ordinary : PrefixTicket.check seed322 block322=true := PrefixTicket.fastVectorCheck_implies checked322
theorem block322_valid : ∀ r∈block322,r.valid := PrefixTicket.checked_valid seed322_valid checked322_ordinary

theorem seed323_valid : seed323.valid := by
  have h : seed323=block322.getLastD seed322 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed322_valid checked322_ordinary
theorem checked323_ordinary : PrefixTicket.check seed323 block323=true := PrefixTicket.fastVectorCheck_implies checked323
theorem block323_valid : ∀ r∈block323,r.valid := PrefixTicket.checked_valid seed323_valid checked323_ordinary

theorem seed324_valid : seed324.valid := by
  have h : seed324=block323.getLastD seed323 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed323_valid checked323_ordinary
theorem checked324_ordinary : PrefixTicket.check seed324 block324=true := PrefixTicket.fastVectorCheck_implies checked324
theorem block324_valid : ∀ r∈block324,r.valid := PrefixTicket.checked_valid seed324_valid checked324_ordinary

theorem seed325_valid : seed325.valid := by
  have h : seed325=block324.getLastD seed324 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed324_valid checked324_ordinary
theorem checked325_ordinary : PrefixTicket.check seed325 block325=true := PrefixTicket.fastVectorCheck_implies checked325
theorem block325_valid : ∀ r∈block325,r.valid := PrefixTicket.checked_valid seed325_valid checked325_ordinary

theorem seed326_valid : seed326.valid := by
  have h : seed326=block325.getLastD seed325 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed325_valid checked325_ordinary
theorem checked326_ordinary : PrefixTicket.check seed326 block326=true := PrefixTicket.fastVectorCheck_implies checked326
theorem block326_valid : ∀ r∈block326,r.valid := PrefixTicket.checked_valid seed326_valid checked326_ordinary

theorem seed327_valid : seed327.valid := by
  have h : seed327=block326.getLastD seed326 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed326_valid checked326_ordinary
theorem checked327_ordinary : PrefixTicket.check seed327 block327=true := PrefixTicket.fastVectorCheck_implies checked327
theorem block327_valid : ∀ r∈block327,r.valid := PrefixTicket.checked_valid seed327_valid checked327_ordinary

theorem seed328_valid : seed328.valid := by
  have h : seed328=block327.getLastD seed327 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed327_valid checked327_ordinary
theorem checked328_ordinary : PrefixTicket.check seed328 block328=true := PrefixTicket.fastVectorCheck_implies checked328
theorem block328_valid : ∀ r∈block328,r.valid := PrefixTicket.checked_valid seed328_valid checked328_ordinary

theorem seed329_valid : seed329.valid := by
  have h : seed329=block328.getLastD seed328 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed328_valid checked328_ordinary
theorem checked329_ordinary : PrefixTicket.check seed329 block329=true := PrefixTicket.fastVectorCheck_implies checked329
theorem block329_valid : ∀ r∈block329,r.valid := PrefixTicket.checked_valid seed329_valid checked329_ordinary

theorem seed330_valid : seed330.valid := by
  have h : seed330=block329.getLastD seed329 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed329_valid checked329_ordinary
theorem checked330_ordinary : PrefixTicket.check seed330 block330=true := PrefixTicket.fastVectorCheck_implies checked330
theorem block330_valid : ∀ r∈block330,r.valid := PrefixTicket.checked_valid seed330_valid checked330_ordinary

theorem seed331_valid : seed331.valid := by
  have h : seed331=block330.getLastD seed330 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed330_valid checked330_ordinary
theorem checked331_ordinary : PrefixTicket.check seed331 block331=true := PrefixTicket.fastVectorCheck_implies checked331
theorem block331_valid : ∀ r∈block331,r.valid := PrefixTicket.checked_valid seed331_valid checked331_ordinary

theorem seed332_valid : seed332.valid := by
  have h : seed332=block331.getLastD seed331 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed331_valid checked331_ordinary
theorem checked332_ordinary : PrefixTicket.check seed332 block332=true := PrefixTicket.fastVectorCheck_implies checked332
theorem block332_valid : ∀ r∈block332,r.valid := PrefixTicket.checked_valid seed332_valid checked332_ordinary

theorem seed333_valid : seed333.valid := by
  have h : seed333=block332.getLastD seed332 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed332_valid checked332_ordinary
theorem checked333_ordinary : PrefixTicket.check seed333 block333=true := PrefixTicket.fastVectorCheck_implies checked333
theorem block333_valid : ∀ r∈block333,r.valid := PrefixTicket.checked_valid seed333_valid checked333_ordinary

theorem seed334_valid : seed334.valid := by
  have h : seed334=block333.getLastD seed333 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed333_valid checked333_ordinary
theorem checked334_ordinary : PrefixTicket.check seed334 block334=true := PrefixTicket.fastVectorCheck_implies checked334
theorem block334_valid : ∀ r∈block334,r.valid := PrefixTicket.checked_valid seed334_valid checked334_ordinary

theorem seed335_valid : seed335.valid := by
  have h : seed335=block334.getLastD seed334 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed334_valid checked334_ordinary
theorem checked335_ordinary : PrefixTicket.check seed335 block335=true := PrefixTicket.fastVectorCheck_implies checked335
theorem block335_valid : ∀ r∈block335,r.valid := PrefixTicket.checked_valid seed335_valid checked335_ordinary

def group13 : List PrefixTicket := (block312 ++ (block313 ++ (block314 ++ (block315 ++ (block316 ++ (block317 ++ (block318 ++ (block319 ++ (block320 ++ (block321 ++ (block322 ++ (block323 ++ (block324 ++ (block325 ++ (block326 ++ (block327 ++ (block328 ++ (block329 ++ (block330 ++ (block331 ++ (block332 ++ (block333 ++ (block334 ++ block335)))))))))))))))))))))))
theorem group13_valid : ∀ r∈group13,r.valid := appendValid block312_valid (appendValid block313_valid (appendValid block314_valid (appendValid block315_valid (appendValid block316_valid (appendValid block317_valid (appendValid block318_valid (appendValid block319_valid (appendValid block320_valid (appendValid block321_valid (appendValid block322_valid (appendValid block323_valid (appendValid block324_valid (appendValid block325_valid (appendValid block326_valid (appendValid block327_valid (appendValid block328_valid (appendValid block329_valid (appendValid block330_valid (appendValid block331_valid (appendValid block332_valid (appendValid block333_valid (appendValid block334_valid (block335_valid)))))))))))))))))))))))



theorem seed336_valid : seed336.valid := by
  have h : seed336=block335.getLastD seed335 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed335_valid checked335_ordinary
theorem checked336_ordinary : PrefixTicket.check seed336 block336=true := PrefixTicket.fastVectorCheck_implies checked336
theorem block336_valid : ∀ r∈block336,r.valid := PrefixTicket.checked_valid seed336_valid checked336_ordinary

theorem seed337_valid : seed337.valid := by
  have h : seed337=block336.getLastD seed336 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed336_valid checked336_ordinary
theorem checked337_ordinary : PrefixTicket.check seed337 block337=true := PrefixTicket.fastVectorCheck_implies checked337
theorem block337_valid : ∀ r∈block337,r.valid := PrefixTicket.checked_valid seed337_valid checked337_ordinary

theorem seed338_valid : seed338.valid := by
  have h : seed338=block337.getLastD seed337 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed337_valid checked337_ordinary
theorem checked338_ordinary : PrefixTicket.check seed338 block338=true := PrefixTicket.fastVectorCheck_implies checked338
theorem block338_valid : ∀ r∈block338,r.valid := PrefixTicket.checked_valid seed338_valid checked338_ordinary

theorem seed339_valid : seed339.valid := by
  have h : seed339=block338.getLastD seed338 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed338_valid checked338_ordinary
theorem checked339_ordinary : PrefixTicket.check seed339 block339=true := PrefixTicket.fastVectorCheck_implies checked339
theorem block339_valid : ∀ r∈block339,r.valid := PrefixTicket.checked_valid seed339_valid checked339_ordinary

theorem seed340_valid : seed340.valid := by
  have h : seed340=block339.getLastD seed339 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed339_valid checked339_ordinary
theorem checked340_ordinary : PrefixTicket.check seed340 block340=true := PrefixTicket.fastVectorCheck_implies checked340
theorem block340_valid : ∀ r∈block340,r.valid := PrefixTicket.checked_valid seed340_valid checked340_ordinary

theorem seed341_valid : seed341.valid := by
  have h : seed341=block340.getLastD seed340 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed340_valid checked340_ordinary
theorem checked341_ordinary : PrefixTicket.check seed341 block341=true := PrefixTicket.fastVectorCheck_implies checked341
theorem block341_valid : ∀ r∈block341,r.valid := PrefixTicket.checked_valid seed341_valid checked341_ordinary

theorem seed342_valid : seed342.valid := by
  have h : seed342=block341.getLastD seed341 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed341_valid checked341_ordinary
theorem checked342_ordinary : PrefixTicket.check seed342 block342=true := PrefixTicket.fastVectorCheck_implies checked342
theorem block342_valid : ∀ r∈block342,r.valid := PrefixTicket.checked_valid seed342_valid checked342_ordinary

theorem seed343_valid : seed343.valid := by
  have h : seed343=block342.getLastD seed342 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed342_valid checked342_ordinary
theorem checked343_ordinary : PrefixTicket.check seed343 block343=true := PrefixTicket.fastVectorCheck_implies checked343
theorem block343_valid : ∀ r∈block343,r.valid := PrefixTicket.checked_valid seed343_valid checked343_ordinary

theorem seed344_valid : seed344.valid := by
  have h : seed344=block343.getLastD seed343 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed343_valid checked343_ordinary
theorem checked344_ordinary : PrefixTicket.check seed344 block344=true := PrefixTicket.fastVectorCheck_implies checked344
theorem block344_valid : ∀ r∈block344,r.valid := PrefixTicket.checked_valid seed344_valid checked344_ordinary

theorem seed345_valid : seed345.valid := by
  have h : seed345=block344.getLastD seed344 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed344_valid checked344_ordinary
theorem checked345_ordinary : PrefixTicket.check seed345 block345=true := PrefixTicket.fastVectorCheck_implies checked345
theorem block345_valid : ∀ r∈block345,r.valid := PrefixTicket.checked_valid seed345_valid checked345_ordinary

theorem seed346_valid : seed346.valid := by
  have h : seed346=block345.getLastD seed345 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed345_valid checked345_ordinary
theorem checked346_ordinary : PrefixTicket.check seed346 block346=true := PrefixTicket.fastVectorCheck_implies checked346
theorem block346_valid : ∀ r∈block346,r.valid := PrefixTicket.checked_valid seed346_valid checked346_ordinary

theorem seed347_valid : seed347.valid := by
  have h : seed347=block346.getLastD seed346 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed346_valid checked346_ordinary
theorem checked347_ordinary : PrefixTicket.check seed347 block347=true := PrefixTicket.fastVectorCheck_implies checked347
theorem block347_valid : ∀ r∈block347,r.valid := PrefixTicket.checked_valid seed347_valid checked347_ordinary

theorem seed348_valid : seed348.valid := by
  have h : seed348=block347.getLastD seed347 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed347_valid checked347_ordinary
theorem checked348_ordinary : PrefixTicket.check seed348 block348=true := PrefixTicket.fastVectorCheck_implies checked348
theorem block348_valid : ∀ r∈block348,r.valid := PrefixTicket.checked_valid seed348_valid checked348_ordinary

theorem seed349_valid : seed349.valid := by
  have h : seed349=block348.getLastD seed348 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed348_valid checked348_ordinary
theorem checked349_ordinary : PrefixTicket.check seed349 block349=true := PrefixTicket.fastVectorCheck_implies checked349
theorem block349_valid : ∀ r∈block349,r.valid := PrefixTicket.checked_valid seed349_valid checked349_ordinary

theorem seed350_valid : seed350.valid := by
  have h : seed350=block349.getLastD seed349 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed349_valid checked349_ordinary
theorem checked350_ordinary : PrefixTicket.check seed350 block350=true := PrefixTicket.fastVectorCheck_implies checked350
theorem block350_valid : ∀ r∈block350,r.valid := PrefixTicket.checked_valid seed350_valid checked350_ordinary

theorem seed351_valid : seed351.valid := by
  have h : seed351=block350.getLastD seed350 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed350_valid checked350_ordinary
theorem checked351_ordinary : PrefixTicket.check seed351 block351=true := PrefixTicket.fastVectorCheck_implies checked351
theorem block351_valid : ∀ r∈block351,r.valid := PrefixTicket.checked_valid seed351_valid checked351_ordinary

theorem seed352_valid : seed352.valid := by
  have h : seed352=block351.getLastD seed351 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed351_valid checked351_ordinary
theorem checked352_ordinary : PrefixTicket.check seed352 block352=true := PrefixTicket.fastVectorCheck_implies checked352
theorem block352_valid : ∀ r∈block352,r.valid := PrefixTicket.checked_valid seed352_valid checked352_ordinary

theorem seed353_valid : seed353.valid := by
  have h : seed353=block352.getLastD seed352 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed352_valid checked352_ordinary
theorem checked353_ordinary : PrefixTicket.check seed353 block353=true := PrefixTicket.fastVectorCheck_implies checked353
theorem block353_valid : ∀ r∈block353,r.valid := PrefixTicket.checked_valid seed353_valid checked353_ordinary

theorem seed354_valid : seed354.valid := by
  have h : seed354=block353.getLastD seed353 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed353_valid checked353_ordinary
theorem checked354_ordinary : PrefixTicket.check seed354 block354=true := PrefixTicket.fastVectorCheck_implies checked354
theorem block354_valid : ∀ r∈block354,r.valid := PrefixTicket.checked_valid seed354_valid checked354_ordinary

theorem seed355_valid : seed355.valid := by
  have h : seed355=block354.getLastD seed354 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed354_valid checked354_ordinary
theorem checked355_ordinary : PrefixTicket.check seed355 block355=true := PrefixTicket.fastVectorCheck_implies checked355
theorem block355_valid : ∀ r∈block355,r.valid := PrefixTicket.checked_valid seed355_valid checked355_ordinary

theorem seed356_valid : seed356.valid := by
  have h : seed356=block355.getLastD seed355 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed355_valid checked355_ordinary
theorem checked356_ordinary : PrefixTicket.check seed356 block356=true := PrefixTicket.fastVectorCheck_implies checked356
theorem block356_valid : ∀ r∈block356,r.valid := PrefixTicket.checked_valid seed356_valid checked356_ordinary

theorem seed357_valid : seed357.valid := by
  have h : seed357=block356.getLastD seed356 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed356_valid checked356_ordinary
theorem checked357_ordinary : PrefixTicket.check seed357 block357=true := PrefixTicket.fastVectorCheck_implies checked357
theorem block357_valid : ∀ r∈block357,r.valid := PrefixTicket.checked_valid seed357_valid checked357_ordinary

theorem seed358_valid : seed358.valid := by
  have h : seed358=block357.getLastD seed357 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed357_valid checked357_ordinary
theorem checked358_ordinary : PrefixTicket.check seed358 block358=true := PrefixTicket.fastVectorCheck_implies checked358
theorem block358_valid : ∀ r∈block358,r.valid := PrefixTicket.checked_valid seed358_valid checked358_ordinary

theorem seed359_valid : seed359.valid := by
  have h : seed359=block358.getLastD seed358 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed358_valid checked358_ordinary
theorem checked359_ordinary : PrefixTicket.check seed359 block359=true := PrefixTicket.fastVectorCheck_implies checked359
theorem block359_valid : ∀ r∈block359,r.valid := PrefixTicket.checked_valid seed359_valid checked359_ordinary

def group14 : List PrefixTicket := (block336 ++ (block337 ++ (block338 ++ (block339 ++ (block340 ++ (block341 ++ (block342 ++ (block343 ++ (block344 ++ (block345 ++ (block346 ++ (block347 ++ (block348 ++ (block349 ++ (block350 ++ (block351 ++ (block352 ++ (block353 ++ (block354 ++ (block355 ++ (block356 ++ (block357 ++ (block358 ++ block359)))))))))))))))))))))))
theorem group14_valid : ∀ r∈group14,r.valid := appendValid block336_valid (appendValid block337_valid (appendValid block338_valid (appendValid block339_valid (appendValid block340_valid (appendValid block341_valid (appendValid block342_valid (appendValid block343_valid (appendValid block344_valid (appendValid block345_valid (appendValid block346_valid (appendValid block347_valid (appendValid block348_valid (appendValid block349_valid (appendValid block350_valid (appendValid block351_valid (appendValid block352_valid (appendValid block353_valid (appendValid block354_valid (appendValid block355_valid (appendValid block356_valid (appendValid block357_valid (appendValid block358_valid (block359_valid)))))))))))))))))))))))



theorem seed360_valid : seed360.valid := by
  have h : seed360=block359.getLastD seed359 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed359_valid checked359_ordinary
theorem checked360_ordinary : PrefixTicket.check seed360 block360=true := PrefixTicket.fastVectorCheck_implies checked360
theorem block360_valid : ∀ r∈block360,r.valid := PrefixTicket.checked_valid seed360_valid checked360_ordinary

theorem seed361_valid : seed361.valid := by
  have h : seed361=block360.getLastD seed360 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed360_valid checked360_ordinary
theorem checked361_ordinary : PrefixTicket.check seed361 block361=true := PrefixTicket.fastVectorCheck_implies checked361
theorem block361_valid : ∀ r∈block361,r.valid := PrefixTicket.checked_valid seed361_valid checked361_ordinary

theorem seed362_valid : seed362.valid := by
  have h : seed362=block361.getLastD seed361 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed361_valid checked361_ordinary
theorem checked362_ordinary : PrefixTicket.check seed362 block362=true := PrefixTicket.fastVectorCheck_implies checked362
theorem block362_valid : ∀ r∈block362,r.valid := PrefixTicket.checked_valid seed362_valid checked362_ordinary

theorem seed363_valid : seed363.valid := by
  have h : seed363=block362.getLastD seed362 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed362_valid checked362_ordinary
theorem checked363_ordinary : PrefixTicket.check seed363 block363=true := PrefixTicket.fastVectorCheck_implies checked363
theorem block363_valid : ∀ r∈block363,r.valid := PrefixTicket.checked_valid seed363_valid checked363_ordinary

theorem seed364_valid : seed364.valid := by
  have h : seed364=block363.getLastD seed363 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed363_valid checked363_ordinary
theorem checked364_ordinary : PrefixTicket.check seed364 block364=true := PrefixTicket.fastVectorCheck_implies checked364
theorem block364_valid : ∀ r∈block364,r.valid := PrefixTicket.checked_valid seed364_valid checked364_ordinary

theorem seed365_valid : seed365.valid := by
  have h : seed365=block364.getLastD seed364 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed364_valid checked364_ordinary
theorem checked365_ordinary : PrefixTicket.check seed365 block365=true := PrefixTicket.fastVectorCheck_implies checked365
theorem block365_valid : ∀ r∈block365,r.valid := PrefixTicket.checked_valid seed365_valid checked365_ordinary

theorem seed366_valid : seed366.valid := by
  have h : seed366=block365.getLastD seed365 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed365_valid checked365_ordinary
theorem checked366_ordinary : PrefixTicket.check seed366 block366=true := PrefixTicket.fastVectorCheck_implies checked366
theorem block366_valid : ∀ r∈block366,r.valid := PrefixTicket.checked_valid seed366_valid checked366_ordinary

theorem seed367_valid : seed367.valid := by
  have h : seed367=block366.getLastD seed366 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed366_valid checked366_ordinary
theorem checked367_ordinary : PrefixTicket.check seed367 block367=true := PrefixTicket.fastVectorCheck_implies checked367
theorem block367_valid : ∀ r∈block367,r.valid := PrefixTicket.checked_valid seed367_valid checked367_ordinary

theorem seed368_valid : seed368.valid := by
  have h : seed368=block367.getLastD seed367 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed367_valid checked367_ordinary
theorem checked368_ordinary : PrefixTicket.check seed368 block368=true := PrefixTicket.fastVectorCheck_implies checked368
theorem block368_valid : ∀ r∈block368,r.valid := PrefixTicket.checked_valid seed368_valid checked368_ordinary

theorem seed369_valid : seed369.valid := by
  have h : seed369=block368.getLastD seed368 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed368_valid checked368_ordinary
theorem checked369_ordinary : PrefixTicket.check seed369 block369=true := PrefixTicket.fastVectorCheck_implies checked369
theorem block369_valid : ∀ r∈block369,r.valid := PrefixTicket.checked_valid seed369_valid checked369_ordinary

theorem seed370_valid : seed370.valid := by
  have h : seed370=block369.getLastD seed369 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed369_valid checked369_ordinary
theorem checked370_ordinary : PrefixTicket.check seed370 block370=true := PrefixTicket.fastVectorCheck_implies checked370
theorem block370_valid : ∀ r∈block370,r.valid := PrefixTicket.checked_valid seed370_valid checked370_ordinary

theorem seed371_valid : seed371.valid := by
  have h : seed371=block370.getLastD seed370 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed370_valid checked370_ordinary
theorem checked371_ordinary : PrefixTicket.check seed371 block371=true := PrefixTicket.fastVectorCheck_implies checked371
theorem block371_valid : ∀ r∈block371,r.valid := PrefixTicket.checked_valid seed371_valid checked371_ordinary

theorem seed372_valid : seed372.valid := by
  have h : seed372=block371.getLastD seed371 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed371_valid checked371_ordinary
theorem checked372_ordinary : PrefixTicket.check seed372 block372=true := PrefixTicket.fastVectorCheck_implies checked372
theorem block372_valid : ∀ r∈block372,r.valid := PrefixTicket.checked_valid seed372_valid checked372_ordinary

theorem seed373_valid : seed373.valid := by
  have h : seed373=block372.getLastD seed372 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed372_valid checked372_ordinary
theorem checked373_ordinary : PrefixTicket.check seed373 block373=true := PrefixTicket.fastVectorCheck_implies checked373
theorem block373_valid : ∀ r∈block373,r.valid := PrefixTicket.checked_valid seed373_valid checked373_ordinary

theorem seed374_valid : seed374.valid := by
  have h : seed374=block373.getLastD seed373 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed373_valid checked373_ordinary
theorem checked374_ordinary : PrefixTicket.check seed374 block374=true := PrefixTicket.fastVectorCheck_implies checked374
theorem block374_valid : ∀ r∈block374,r.valid := PrefixTicket.checked_valid seed374_valid checked374_ordinary

theorem seed375_valid : seed375.valid := by
  have h : seed375=block374.getLastD seed374 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed374_valid checked374_ordinary
theorem checked375_ordinary : PrefixTicket.check seed375 block375=true := PrefixTicket.fastVectorCheck_implies checked375
theorem block375_valid : ∀ r∈block375,r.valid := PrefixTicket.checked_valid seed375_valid checked375_ordinary

theorem seed376_valid : seed376.valid := by
  have h : seed376=block375.getLastD seed375 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed375_valid checked375_ordinary
theorem checked376_ordinary : PrefixTicket.check seed376 block376=true := PrefixTicket.fastVectorCheck_implies checked376
theorem block376_valid : ∀ r∈block376,r.valid := PrefixTicket.checked_valid seed376_valid checked376_ordinary

theorem seed377_valid : seed377.valid := by
  have h : seed377=block376.getLastD seed376 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed376_valid checked376_ordinary
theorem checked377_ordinary : PrefixTicket.check seed377 block377=true := PrefixTicket.fastVectorCheck_implies checked377
theorem block377_valid : ∀ r∈block377,r.valid := PrefixTicket.checked_valid seed377_valid checked377_ordinary

theorem seed378_valid : seed378.valid := by
  have h : seed378=block377.getLastD seed377 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed377_valid checked377_ordinary
theorem checked378_ordinary : PrefixTicket.check seed378 block378=true := PrefixTicket.fastVectorCheck_implies checked378
theorem block378_valid : ∀ r∈block378,r.valid := PrefixTicket.checked_valid seed378_valid checked378_ordinary

theorem seed379_valid : seed379.valid := by
  have h : seed379=block378.getLastD seed378 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed378_valid checked378_ordinary
theorem checked379_ordinary : PrefixTicket.check seed379 block379=true := PrefixTicket.fastVectorCheck_implies checked379
theorem block379_valid : ∀ r∈block379,r.valid := PrefixTicket.checked_valid seed379_valid checked379_ordinary

theorem seed380_valid : seed380.valid := by
  have h : seed380=block379.getLastD seed379 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed379_valid checked379_ordinary
theorem checked380_ordinary : PrefixTicket.check seed380 block380=true := PrefixTicket.fastVectorCheck_implies checked380
theorem block380_valid : ∀ r∈block380,r.valid := PrefixTicket.checked_valid seed380_valid checked380_ordinary

theorem seed381_valid : seed381.valid := by
  have h : seed381=block380.getLastD seed380 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed380_valid checked380_ordinary
theorem checked381_ordinary : PrefixTicket.check seed381 block381=true := PrefixTicket.fastVectorCheck_implies checked381
theorem block381_valid : ∀ r∈block381,r.valid := PrefixTicket.checked_valid seed381_valid checked381_ordinary

theorem seed382_valid : seed382.valid := by
  have h : seed382=block381.getLastD seed381 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed381_valid checked381_ordinary
theorem checked382_ordinary : PrefixTicket.check seed382 block382=true := PrefixTicket.fastVectorCheck_implies checked382
theorem block382_valid : ∀ r∈block382,r.valid := PrefixTicket.checked_valid seed382_valid checked382_ordinary

theorem seed383_valid : seed383.valid := by
  have h : seed383=block382.getLastD seed382 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed382_valid checked382_ordinary
theorem checked383_ordinary : PrefixTicket.check seed383 block383=true := PrefixTicket.fastVectorCheck_implies checked383
theorem block383_valid : ∀ r∈block383,r.valid := PrefixTicket.checked_valid seed383_valid checked383_ordinary

def group15 : List PrefixTicket := (block360 ++ (block361 ++ (block362 ++ (block363 ++ (block364 ++ (block365 ++ (block366 ++ (block367 ++ (block368 ++ (block369 ++ (block370 ++ (block371 ++ (block372 ++ (block373 ++ (block374 ++ (block375 ++ (block376 ++ (block377 ++ (block378 ++ (block379 ++ (block380 ++ (block381 ++ (block382 ++ block383)))))))))))))))))))))))
theorem group15_valid : ∀ r∈group15,r.valid := appendValid block360_valid (appendValid block361_valid (appendValid block362_valid (appendValid block363_valid (appendValid block364_valid (appendValid block365_valid (appendValid block366_valid (appendValid block367_valid (appendValid block368_valid (appendValid block369_valid (appendValid block370_valid (appendValid block371_valid (appendValid block372_valid (appendValid block373_valid (appendValid block374_valid (appendValid block375_valid (appendValid block376_valid (appendValid block377_valid (appendValid block378_valid (appendValid block379_valid (appendValid block380_valid (appendValid block381_valid (appendValid block382_valid (block383_valid)))))))))))))))))))))))

end Second.Frames.MiddlePrefixHigh
