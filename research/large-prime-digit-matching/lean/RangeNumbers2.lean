import RangeIndex
import RationalRecords
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RationalSparse.Range
def tree004 : Tree := .b 1 [.b 1 [.b 1 [.b 1 [.b 1 [.c [1,84],.c [19,1],.c [84,1],.c [21,1],.c [4,1],.c [4,1]],.c [19,1,4],.c [68,1,6],.c [21,1,4],.c [4,1,19],.c [4,1,19]],.c [19,1,4,52],.b 52 [.c [4,3,17],.c [4,17,22],.c [1,4,70],.c [1,4,70],.c [70,1,4],.c [74,1,4]],.c [21,1,4,52],.c [4,1,19,52],.c [4,1,19,52]],.b 1 [.c [1,20,35,58],.c [1,4,21,35],.c [1,20,54,6],.c [1,4,21,35],.c [35,52,1,4],.c [35,52,26,4]],.b 36 [.c [4,3,17,22],.b 4 [.c [4,3,33],.c [4,33,38],.c [1,4,22],.c [1,4,22],.c [22,1,4],.c [26,1,4]],.c [1,4,54,17],.c [1,4,54,17],.c [1,4,54,17],.c [1,4,54,17]],.b 1 [.c [1,20,35,58],.c [1,4,19,37],.c [1,20,54,37],.c [1,4,19,37],.c [37,52,22,4],.c [37,52,1,4]],.b 4 [.c [4,54,17,5],.c [4,17,35,58],.c [4,52,35,1],.c [4,52,35,3],.c [4,1,26,19],.c [4,1,26,19]],.b 4 [.c [4,58,17,3],.c [4,17,35,58],.c [4,52,37,5],.c [4,52,37,1],.c [4,1,22,21],.c [4,1,22,21]]],.b 1 [.b 1 [.c [1,36,51,58],.c [1,4,19,42],.c [36,54,53,1],.c [1,4,19,42],.c [4,1,36,21],.c [4,1,36,21]],.c [1,4,35,21,36],.b 1 [.c [1,36,54,22],.c [1,4,19,36],.c [1,36,54,53],.c [1,4,19,36],.c [1,4,19,51],.c [1,4,19,51]],.c [1,4,35,21,36],.c [35,1,4,21,36],.c [35,1,6,20,21]],.b 1 [.b 1 [.b 1 [.c [1,68,54],.c [19,1,4],.c [1,6,68],.c [21,1,4],.c [4,1,19],.c [4,1,19]],.c [1,4,19,52],.c [1,6,52,38],.c [1,4,19,52],.c [4,1,19,52],.c [4,1,19,52]],.c [1,4,36,19,26],.b 1 [.c [1,52,22,42],.c [1,4,19,26],.c [1,52,6,26],.c [1,4,19,26],.c [1,4,19,26],.c [1,4,19,26]],.c [1,4,36,19,26],.c [1,4,19,26,36],.c [1,4,19,26,36]],.b 1 [.b 1 [.c [1,36,51,58],.c [1,4,19,53],.c [36,54,53,1],.c [1,4,19,53],.c [4,1,36,19],.c [4,1,36,19]],.c [1,4,37,19,36],.b 1 [.c [1,36,58,22],.c [1,4,21,36],.c [1,36,58,51],.c [1,4,21,36],.c [1,4,21,53],.c [1,4,21,53]],.c [1,4,37,19,36],.c [37,1,10,19,20],.c [37,1,4,19,36]],.b 1 [.b 1 [.c [1,36,51,58],.c [19,1,4,42],.c [1,6,36,51],.c [1,4,19,42],.c [4,1,19,36],.c [4,1,19,36]],.c [1,4,21,35,36],.c [1,6,20,35,42],.c [1,4,21,35,36],.c [1,4,21,35,36],.c [1,4,21,35,36]],.b 1 [.b 1 [.c [1,36,51,58],.c [1,4,21,38],.c [1,6,36,51],.c [21,1,4,38],.c [4,1,21,36],.c [4,1,21,36]],.c [1,4,19,37,36],.c [1,10,20,35,42],.c [1,4,19,37,36],.c [1,4,19,37,36],.c [1,4,19,37,36]]]
theorem pass004 : Refutes rec004 := from_check rec004 tree004 (by decide +kernel)
def tree014 : Tree := .b 7 [.b 7 [.c [7,33,8,3,20],.c [7,33,8,40,1],.c [7,1,8,22,40],.c [7,1,6,24,33],.c [7,1,8,22,40],.c [7,1,6,24,33]],.b 7 [.c [7,8,3,33,20],.c [7,8,1,22,33],.c [7,1,8,33,40],.c [7,1,6,24,33],.c [7,1,8,19,33],.c [7,1,6,24,33]],.b 7 [.c [7,3,8,17,35],.c [7,3,8,17,35],.c [7,1,8,20,33],.c [7,1,6,24,33],.c [7,1,8,18,33],.c [7,1,6,24,33]],.b 7 [.c [7,8,3,17,35],.c [7,8,3,17,35],.c [7,1,8,19,33],.c [7,1,6,33,24],.c [7,8,1,40,33],.c [7,1,6,33,24]],.b 7 [.c [7,3,8,17,35],.c [7,3,8,17,35],.c [7,1,8,20,33],.c [7,1,6,20,33],.c [7,1,8,18,35],.c [7,1,6,18,35]],.b 7 [.c [7,8,3,17,35],.c [7,8,3,17,35],.c [7,8,1,19,33],.c [7,40,1,33,8],.c [7,8,1,19,33],.c [7,40,1,6,18]]]
theorem pass014 : Refutes rec014 := from_check rec014 tree014 (by decide +kernel)
def tree027 : Tree := .b 3 [.c [3,7,10,17,2],.c [3,7,10,1,4],.c [3,7,10,20,1],.c [3,23,10,1,4],.c [3,26,7,1,4]]
theorem pass027 : Refutes rec027 := from_check rec027 tree027 (by decide +kernel)
def tree042 : Tree := .b 7 [.c [7,9,19,18,10,21],.c [7,9,19,18,1,10],.c [7,9,1,10,18,21],.c [7,9,19,21,1,10],.c [7,25,3,2,5,26],.c [7,9,19,1,18,21]]
theorem pass042 : Refutes rec042 := from_check rec042 tree042 (by decide +kernel)
def tree051 : Tree := .b 7 [.b 7 [.c [7,33,9,2],.c [7,1,9,22],.c [7,33,1,6],.c [7,1,9,22],.c [7,1,6,25]],.b 7 [.c [7,2,9,17],.c [7,1,9,33],.c [7,1,6,25],.c [7,1,9,33],.c [7,1,6,25]],.b 7 [.c [7,9,2,41],.c [7,1,9,33],.c [7,1,6,33],.c [7,9,1,33],.c [7,1,6,33]],.b 7 [.c [7,2,9,17],.c [7,1,6,41],.c [7,2,9,17],.c [7,1,9,41],.c [7,1,6,19]],.b 7 [.c [7,9,2,17],.c [7,9,1,18],.c [7,41,9,2],.c [7,9,1,18],.c [7,1,6,38]]]
theorem pass051 : Refutes rec051 := from_check rec051 tree051 (by decide +kernel)
def tree053 : Tree := .b 7 [.c [7,10,17,2,3],.c [7,10,18,1,6],.c [7,10,19,1,6],.c [7,10,22,2,3],.c [7,26,1,6,18]]
theorem pass053 : Refutes rec053 := from_check rec053 tree053 (by decide +kernel)
def tree064 : Tree := .b 5 [.b 5 [.c [5,7,39,9,41,22],.c [5,7,39,9,41,22],.c [5,7,39,1,8,9],.c [5,7,39,1,8,9],.c [5,23,1,8,6,25],.c [5,7,39,1,6,25],.c [5,7,39,1,8,6]],.b 5 [.c [5,7,39,9,41,22],.c [5,7,39,9,41,22],.c [5,7,39,1,8,9],.c [5,7,39,9,41,1],.c [5,23,9,41,22,1],.c [5,7,39,9,41,22],.c [5,7,39,25,38,6]],.b 5 [.c [5,7,39,9,22,4],.c [5,7,39,8,1,6],.c [5,7,39,9,22,1],.c [5,7,39,9,41,1],.c [5,23,9,22,1,8],.c [5,7,39,9,22,1],.c [5,7,39,6,25,38]],.b 5 [.c [5,7,39,6,8,25],.c [5,7,39,6,8,1],.c [5,7,39,6,41,1],.c [5,7,39,9,41,1],.c [5,23,6,1,8,18],.c [5,7,39,6,1,25],.c [5,7,39,6,1,8]],.c [5,23,9,22,17,24,2],.b 5 [.c [5,7,39,8,6,25],.c [5,7,39,8,1,6],.c [5,7,39,9,41,22],.c [5,7,39,8,1,9],.c [5,23,8,1,6,25],.c [5,7,39,6,25,38],.c [5,7,39,8,1,6]],.c [5,7,25,6,1,8,18]]
theorem pass064 : Refutes rec064 := from_check rec064 tree064 (by decide +kernel)
def tree067 : Tree := .b 7 [.b 7 [.c [7,9,41,22,4,5],.c [7,9,41,22,33,36],.c [7,1,9,41,22,10],.c [7,1,9,41,22,4],.c [7,1,9,41,4,33],.c [7,1,10,6,25,38],.c [7,1,9,41,22,4]],.b 7 [.c [7,9,41,22,4,5],.c [7,9,41,22,4,5],.c [7,41,6,1,10,33],.c [7,1,9,41,22,4],.c [7,9,41,1,4,33],.c [7,25,38,6,1,10],.c [7,41,22,4,1,9]],.b 7 [.c [7,9,4,5,17,22],.c [7,6,25,38,10,1],.c [7,1,10,6,41,36],.c [7,1,4,21,33,42],.c [7,9,41,4,1,36],.c [7,6,25,38,1,10],.c [7,1,4,21,33,42]],.b 7 [.c [7,9,41,22,4,5],.c [7,9,41,22,1,4],.c [7,41,6,1,10,20],.c [7,9,41,22,4,1],.c [7,9,41,1,4,33],.c [7,25,38,6,1,10],.c [7,41,9,22,4,1]],.b 7 [.c [7,6,25,10,20,17],.c [7,6,25,10,1,20],.c [7,6,41,1,10,18],.c [7,6,25,1,10,21],.c [7,9,41,1,4,33],.c [7,6,25,36,33,1],.c [7,6,25,1,33,21]],.b 7 [.c [7,9,41,22,4,5],.c [7,9,41,22,4,5],.c [7,9,41,22,1,10],.c [7,9,41,22,4,1],.c [7,9,41,1,4,33],.c [7,41,1,10,6,18],.c [7,9,41,22,4,1]],.b 7 [.c [7,9,41,22,4,5],.c [7,41,22,4,5,17],.c [7,41,6,1,10,18],.c [7,41,9,22,4,1],.c [7,9,41,1,10,20],.c [7,25,38,6,10,1],.c [7,41,22,4,1,9]]]
theorem pass067 : Refutes rec067 := from_check rec067 tree067 (by decide +kernel)
def tree078 : Tree := .b 6 [.c [6,7,17,2],.c [6,7,1,4],.c [6,7,20,1],.c [6,23,1,4]]
theorem pass078 : Refutes rec078 := from_check rec078 tree078 (by decide +kernel)
def tree079 : Tree := .b 6 [.b 6 [.c [6,7,39,33],.c [6,7,39,33],.c [6,7,39,1],.c [6,23,1,8],.c [6,7,39,1]],.b 6 [.c [6,7,39,8],.c [6,7,39,1],.c [6,7,39,1],.c [6,23,1,8],.c [6,7,39,1]],.b 6 [.c [6,7,39,4],.c [6,7,39,8],.c [6,7,39,1],.c [6,23,1,8],.c [6,7,39,1]],.c [6,23,1,8,18],.b 6 [.c [6,7,39,8],.c [6,7,39,8],.c [6,7,39,40],.c [6,23,8,1],.c [6,7,39,40]]]
theorem pass079 : Refutes rec079 := from_check rec079 tree079 (by decide +kernel)
def tree104 : Tree := .b 6 [.c [6,7,17,2,5],.c [6,7,18,1,10],.c [6,7,21,1,10],.c [6,23,1,10,18],.c [6,7,26,2,5]]
theorem pass104 : Refutes rec104 := from_check rec104 tree104 (by decide +kernel)
def tree121 : Tree := .c [1,2,6,8]
theorem pass121 : Refutes rec121 := from_check rec121 tree121 (by decide +kernel)
def tree129 : Tree := .c [1,2,7,9,10]
theorem pass129 : Refutes rec129 := from_check rec129 tree129 (by decide +kernel)
def tree134 : Tree := .b 5 [.c [5,7,17,3,4,22],.c [5,7,1,4,9,22],.c [5,7,20,1,19,6],.c [5,7,1,19,9,4],.c [5,23,1,19,9,4],.c [5,7,1,19,4,22]]
theorem pass134 : Refutes rec134 := from_check rec134 tree134 (by decide +kernel)
def tree147 : Tree := .b 1 [.b 1 [.c [1,7,39,4],.c [1,7,39,3],.c [1,7,39,3],.c [1,23,3,8],.c [1,7,39,3]],.b 1 [.c [1,7,39,4],.c [1,7,39,3],.c [1,7,39,3],.c [1,23,4,6],.c [1,7,39,4]],.c [1,7,22,3,8],.c [1,23,3,8,20],.c [1,7,24,4,6]]
theorem pass147 : Refutes rec147 := from_check rec147 tree147 (by decide +kernel)
def tree150 : Tree := .b 1 [.b 1 [.c [1,7,39,10,42],.c [1,7,39,10,42],.c [1,7,39,10,42],.c [1,10,42,23,3],.c [1,7,39,10,42],.c [1,7,39,26,3]],.b 1 [.c [1,7,39,10,42],.c [1,7,39,10,42],.c [1,7,39,10,42],.c [1,10,42,23,4],.c [1,7,39,10,42],.c [1,7,39,26,4]],.c [1,7,10,22,3,8],.c [1,23,10,3,8,20],.c [1,7,10,24,4,6],.c [1,26,7,3,8,20]]
theorem pass150 : Refutes rec150 := from_check rec150 tree150 (by decide +kernel)
def tree159 : Tree := .c [1,3,4,7,10]
theorem pass159 : Refutes rec159 := from_check rec159 tree159 (by decide +kernel)
def tree166 : Tree := .b 5 [.c [5,7,8,17,3],.c [5,7,8,1,9],.c [5,23,8,1,9],.c [5,24,7,1,9],.c [5,7,8,25,1]]
theorem pass166 : Refutes rec166 := from_check rec166 tree166 (by decide +kernel)
def tree167 : Tree := .b 5 [.c [5,7,8,10,17,3],.c [5,7,8,10,1,9],.c [5,23,8,10,1,9],.c [5,24,7,10,1,9],.c [5,7,8,10,25,1],.c [5,26,7,8,1,9]]
theorem pass167 : Refutes rec167 := from_check rec167 tree167 (by decide +kernel)
def tree177 : Tree := .b 7 [.c [7,8,17,3],.c [7,8,1,9],.c [7,24,1,9],.c [7,8,25,1]]
theorem pass177 : Refutes rec177 := from_check rec177 tree177 (by decide +kernel)
def tree179 : Tree := .b 1 [.c [1,25],.c [1,19]]
theorem pass179 : Refutes rec179 := from_check rec179 tree179 (by decide +kernel)
def tree182 : Tree := .c [1,4,5,6,7]
theorem pass182 : Refutes rec182 := from_check rec182 tree182 (by decide +kernel)
def tree184 : Tree := .b 1 [.b 1 [.c [1,7,39,9,22,5],.c [1,7,39,9,4,22],.c [1,7,39,9,41,4],.c [1,23,9,4,10,21],.c [1,39,7,9,4,10],.c [1,7,39,6,25,38],.c [1,39,5,8,6,25]],.b 1 [.c [1,7,39,5,9,41],.c [1,7,39,9,41,22],.c [1,7,39,5,8,9],.c [1,23,5,8,6,25],.c [1,39,5,6,25,38],.c [1,7,39,5,6,25],.c [1,39,7,5,8,6]],.c [1,7,9,4,10,21,24],.c [1,23,9,22,4,10,21],.c [1,7,9,22,24,4,10],.c [1,7,25,6,5,8,26],.c [1,7,9,22,4,21,24]]
theorem pass184 : Refutes rec184 := from_check rec184 tree184 (by decide +kernel)
def tree197 : Tree := .c [1,4,5,7,10]
theorem pass197 : Refutes rec197 := from_check rec197 tree197 (by decide +kernel)
def tree209 : Tree := .c [1,4,7,8,9]
theorem pass209 : Refutes rec209 := from_check rec209 tree209 (by decide +kernel)
def tree217 : Tree := .c [1,5,6,7,8,9,10]
theorem pass217 : Refutes rec217 := from_check rec217 tree217 (by decide +kernel)
def tree225 : Tree := .c [1,5,9,10]
theorem pass225 : Refutes rec225 := from_check rec225 tree225 (by decide +kernel)
def tree233 : Tree := .c [1,7,8,9,10]
theorem pass233 : Refutes rec233 := from_check rec233 tree233 (by decide +kernel)
def tree237 : Tree := .b 5 [.b 5 [.c [5,7,39,34,8],.c [5,7,39,2,8],.c [5,7,39,34,2],.c [5,7,39,2,8],.c [5,23,2,6,24],.c [5,7,39,2,6]],.b 5 [.c [5,7,39,3,8],.c [5,7,39,2,8],.c [5,7,39,2,6],.c [5,7,39,2,8],.c [5,23,2,6,24],.c [5,7,39,2,6]],.b 5 [.c [5,7,39,8,3],.c [5,7,39,2,8],.c [5,7,39,2,6],.c [5,7,39,8,2],.c [5,23,2,6,19],.c [5,7,39,2,6]],.b 5 [.c [5,7,39,3,8],.c [5,7,39,2,6],.c [5,7,39,3,8],.c [5,7,39,2,8],.c [5,23,2,6,24],.c [5,7,39,2,6]],.c [5,23,2,6,19,24],.b 5 [.c [5,7,39,8,3],.c [5,7,39,8,2],.c [5,7,39,40,8],.c [5,7,39,8,2],.c [5,23,8,2,40],.c [5,7,39,40,2]]]
theorem pass237 : Refutes rec237 := from_check rec237 tree237 (by decide +kernel)
def tree246 : Tree := .b 3 [.b 3 [.c [3,7,39,34,8],.c [3,7,39,34,2],.c [3,7,39,2,8],.c [3,23,2,8,34],.c [3,7,39,2,10],.c [3,7,39,2,8]],.b 3 [.c [3,7,39,8,5],.c [3,7,39,2,10],.c [3,7,39,2,8],.c [3,23,2,8,34],.c [3,7,39,2,10],.c [3,7,39,8,2]],.b 3 [.c [3,7,39,5,8],.c [3,7,39,2,10],.c [3,7,39,2,8],.c [3,23,2,8,34],.c [3,7,39,2,10],.c [3,7,39,2,8]],.b 3 [.c [3,7,39,8,5],.c [3,7,39,34,40],.c [3,7,39,2,8],.c [3,39,2,8,34],.c [3,7,39,2,10],.c [3,7,39,2,8]],.b 3 [.c [3,7,39,8,5],.c [3,7,39,40,8],.c [3,7,39,8,2],.c [3,23,8,2,40],.c [3,7,39,40,2],.c [3,7,39,8,2]],.b 3 [.c [3,7,39,5,8],.c [3,7,39,5,8],.c [3,7,39,2,8],.c [3,23,2,10,24],.c [3,7,39,2,10],.c [3,7,39,2,8]]]
theorem pass246 : Refutes rec246 := from_check rec246 tree246 (by decide +kernel)
def tree248 : Tree := .b 3 [.b 7 [.c [7,9,39,10,21],.c [7,9,19,5,26],.c [7,3,9,39,5],.c [7,9,2,3,10],.c [7,25,2,10,21],.c [7,3,9,41,4]],.c [3,7,9,20,2,10],.c [7,9,3,21,2,10],.c [3,23,9,2,10,20],.c [25,7,3,2,10,20],.c [3,7,9,26,4,5]]
theorem pass248 : Refutes rec248 := from_check rec248 tree248 (by decide +kernel)
def tree250 : Tree := .b 3 [.b 3 [.c [3,34,8,5],.c [3,34,2,10],.c [3,2,8,26],.c [3,2,10,24],.c [3,2,8,26]],.b 3 [.c [3,8,5,40],.c [3,2,10,34],.c [3,2,8,34],.c [3,2,10,34],.c [3,8,2,34]],.b 3 [.c [3,5,8,18],.c [3,2,10,24],.c [3,2,8,34],.c [3,2,10,24],.c [3,2,8,34]],.b 3 [.c [3,8,5,18],.c [3,40,8,5],.c [3,8,2,21],.c [3,40,2,10],.c [3,8,2,21]],.b 3 [.c [3,5,8,18],.c [3,5,8,18],.c [3,2,8,40],.c [3,2,10,20],.c [3,2,8,40]]]
theorem pass250 : Refutes rec250 := from_check rec250 tree250 (by decide +kernel)
def tree253 : Tree := .b 7 [.b 7 [.c [7,10,42,8,9,34],.c [7,10,42,8,2,9],.c [7,10,42,9,2,8],.c [7,10,42,2,8,9],.c [7,10,42,2,9,24],.c [7,10,42,2,8,25],.c [7,26,2,8,9,34]],.b 7 [.c [7,10,42,8,9,41],.c [7,10,42,8,9,2],.c [7,10,42,9,2,8],.c [7,10,42,2,8,9],.c [7,10,42,9,2,41],.c [7,10,42,8,2,20],.c [7,26,8,2,9,41]],.b 7 [.c [7,10,42,8,9,40],.c [7,10,42,8,2,9],.c [7,10,42,8,9,2],.c [7,10,42,8,40,34],.c [7,10,42,9,2,19],.c [7,10,42,8,2,40],.c [7,26,8,2,9,40]],.b 7 [.c [7,10,42,8,9,40],.c [7,10,42,9,8,2],.c [7,10,42,8,9,2],.c [7,10,42,8,40,41],.c [7,10,42,9,2,41],.c [7,10,42,8,2,40],.c [7,26,8,2,9,40]],.b 7 [.c [7,10,42,8,9,40],.c [7,10,42,8,9,2],.c [7,10,42,40,41,9],.c [7,10,42,8,40,34],.c [10,42,40,41,9,2],.c [10,42,8,2,40,34],.c [26,7,8,2,9,19]],.b 7 [.c [7,10,42,9,8,40],.c [7,10,42,9,8,2],.c [7,10,42,9,41,40],.c [7,10,42,41,40,8],.c [10,42,9,2,41,40],.c [7,10,42,41,40,8],.c [26,7,9,2,8,41]],.b 7 [.c [7,10,42,8,9,40],.c [7,10,42,8,9,2],.c [7,10,42,9,41,34],.c [7,10,42,8,40,34],.c [10,42,9,2,41,34],.c [10,42,8,2,40,34],.c [42,7,8,2,9,19]]]
theorem pass253 : Refutes rec253 := from_check rec253 tree253 (by decide +kernel)
def tree258 : Tree := .b 3 [.c [3,7,10,18,4],.c [3,7,10,2,8],.c [3,23,10,2,8],.c [3,7,10,24,2],.c [3,26,7,2,8]]
theorem pass258 : Refutes rec258 := from_check rec258 tree258 (by decide +kernel)
def tree269 : Tree := .c [2,3,5,7,8]
theorem pass269 : Refutes rec269 := from_check rec269 tree269 (by decide +kernel)
def tree277 : Tree := .c [2,3,5,8,10]
theorem pass277 : Refutes rec277 := from_check rec277 tree277 (by decide +kernel)
def tree289 : Tree := .c [2,3,7,8,9]
theorem pass289 : Refutes rec289 := from_check rec289 tree289 (by decide +kernel)
def tree297 : Tree := .c [2,4,5,6,7]
theorem pass297 : Refutes rec297 := from_check rec297 tree297 (by decide +kernel)
def tree303 : Tree := .b 7 [.c [7,9,22,18,4,5],.c [7,9,22,18,5,26],.c [7,9,22,2,10,21],.c [7,9,2,10,20,21],.c [7,25,6,2,10,21],.c [7,9,22,26,4,5]]
theorem pass303 : Refutes rec303 := from_check rec303 tree303 (by decide +kernel)
def tree310 : Tree := .b 5 [.c [5,7,9,18,4],.c [5,7,9,2,8],.c [5,23,9,2,8],.c [5,7,9,24,2],.c [5,25,7,2,8]]
theorem pass310 : Refutes rec310 := from_check rec310 tree310 (by decide +kernel)
def tree317 : Tree := .b 9 [.c [9,18,4,5],.c [9,20,2,10],.c [9,21,2,10],.c [9,26,4,5]]
theorem pass317 : Refutes rec317 := from_check rec317 tree317 (by decide +kernel)
def tree326 : Tree := .b 2 [.c [2,20,6],.c [2,4,9],.c [2,25,4]]
theorem pass326 : Refutes rec326 := from_check rec326 tree326 (by decide +kernel)
def tree333 : Tree := .c [2,4,9]
theorem pass333 : Refutes rec333 := from_check rec333 tree333 (by decide +kernel)
def tree341 : Tree := .c [2,5,6,9]
theorem pass341 : Refutes rec341 := from_check rec341 tree341 (by decide +kernel)
def tree349 : Tree := .c [2,6,7,8,9,10]
theorem pass349 : Refutes rec349 := from_check rec349 tree349 (by decide +kernel)
def tree357 : Tree := .c [2,9,10]
theorem pass357 : Refutes rec357 := from_check rec357 tree357 (by decide +kernel)
def tree366 : Tree := .b 3 [.b 3 [.c [3,10,36,42],.c [3,8,36,21],.c [22,3,36,42],.c [36,42,4,6],.c [36,42,5,6]],.b 3 [.c [3,10,37,20],.c [3,8,36,42],.c [22,3,36,42],.c [37,40,4,6],.c [37,40,5,6]],.b 3 [.c [20,3,10,40],.c [21,3,8,42],.b 3 [.c [20,3,10],.c [21,3,8],.b 3 [.c [20,3],.c [21,3],.c [3,70],.c [6,5],.c [6,4]],.c [6,5,20],.c [6,4,21]],.c [6,5,20,38],.c [6,4,21,38]],.b 3 [.c [3,10,20,38],.c [3,8,21,36],.c [3,22,36,42],.c [3,10,20,38],.c [3,8,21,36]],.b 3 [.c [3,10,20,37],.c [3,8,21,38],.c [3,22,36,42],.c [3,10,20,37],.c [3,8,21,38]]]
theorem pass366 : Refutes rec366 := from_check rec366 tree366 (by decide +kernel)
def tree383 : Tree := .c [3,4,8,9,10]
theorem pass383 : Refutes rec383 := from_check rec383 tree383 (by decide +kernel)
def tree388 : Tree := .b 7 [.c [7,8,19,5,6],.c [7,8,21,3,10],.c [7,8,22,3,10],.c [7,24,3,10,21],.c [7,8,26,5,6]]
theorem pass388 : Refutes rec388 := from_check rec388 tree388 (by decide +kernel)
def tree391 : Tree := .b 7 [.c [7,19,5,6],.c [7,21,3,10],.c [7,22,3,10],.c [7,26,5,6]]
theorem pass391 : Refutes rec391 := from_check rec391 tree391 (by decide +kernel)
def tree395 : Tree := .c [3,5,7,8,9,10]
theorem pass395 : Refutes rec395 := from_check rec395 tree395 (by decide +kernel)
def tree406 : Tree := .c [4,5,6,8]
theorem pass406 : Refutes rec406 := from_check rec406 tree406 (by decide +kernel)
def tree424 : Tree := .c [4,7,9]
theorem pass424 : Refutes rec424 := from_check rec424 tree424 (by decide +kernel)
def tree432 : Tree := .c [5,6,7,8]
theorem pass432 : Refutes rec432 := from_check rec432 tree432 (by decide +kernel)
def tree440 : Tree := .c [5,6,8,9]
theorem pass440 : Refutes rec440 := from_check rec440 tree440 (by decide +kernel)
def tree448 : Tree := .c [5,7,8,9,10]
theorem pass448 : Refutes rec448 := from_check rec448 tree448 (by decide +kernel)
theorem passBatch2 : ∀ b ∈ batch2, Refutes b := by
  refine List.forall_mem_cons.mpr ⟨pass004,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass014,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass027,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass042,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass051,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass053,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass064,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass067,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass078,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass079,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass104,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass121,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass129,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass134,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass147,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass150,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass159,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass166,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass167,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass177,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass179,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass182,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass184,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass197,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass209,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass217,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass225,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass233,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass237,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass246,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass248,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass250,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass253,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass258,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass269,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass277,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass289,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass297,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass303,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass310,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass317,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass326,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass333,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass341,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass349,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass357,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass366,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass383,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass388,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass391,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass395,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass406,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass424,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass432,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass440,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass448,?_⟩
  simp

end RationalSparse.Range
